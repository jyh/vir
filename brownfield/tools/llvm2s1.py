#!/usr/bin/env python3
"""llvm2s1.py — T, the brownfield translator: clang -O0 textual LLVM IR (one function, the first subset) -> a VIRC.Code term.

MECHANICAL AND UNTRUSTED (seat brief 2026-11-28-vir-BROWNFIELD-BRIEF.md §3 + Addendum 1). Nothing it emits is believed: the proof is
about the term it prints, and a mistranslation is caught by a witness, a differential run against the native binary, or the
equivalence edge. A construct outside the first subset is REJECTED (rc 3), never guessed.

Shape of the output (Addendum 1): ONE closed `fix` dispatcher per function, taking pair(tag, state). The state is a right-nested
tuple of: the function's non-pointer parameters, its promoted scalar slots, and the cap of each region (pointer parameters and
array allocas). Every branch is a tail `app` of the dispatcher to itself. A pointer is (region, offset): loads and stores use the
region's cap and the offset expression. nsw/nuw arithmetic is followed by a range test whose failure is the canonical fault
`app (const (int 0)) (const (int 0))` (a stuck S1 state).

usage: llvm2s1.py FILE.ll [--lean NAME] [--table OUT.tsv] [--eval ARGS]   (rc 0 ok, 3 rejected, 2 usage)
       llvm2s1.py --selftest
THE HARDENED MODE FOR A NEW INTAKE (row 733, a decision, not a default): add `--poison-join` (an unwritten i8 cell FAULTS
instead of reading L2's zero fill, in a form the S2-B chain types: RESULTS-T-POISONJOIN, RESULTS-HARDENED-ZV-5) and `--movechk`
(or `--movechk-join`), and `--movechk-formed` (row 737: a pointer formed in registers is probed where it escapes, by a ptrtoint,
a `ret ptr` or a null compare: RESULTS-T-MOVEFORM). The defaults stay OFF so every recorded command line reprints its stored term
byte for byte.
Two MECHANICAL opt-ins (row 910, PREDICTIONS-T-VOIDNOT): `--void-ret` reads `ret void` as `ret i32 0` (DECLARED DEVIATION: the
term returns 0, which the C caller never sees); `--bool-not` reads `%x = xor i1 A, true` (a C `!` whose value is used) as L1's
`not A`; in layer mode too since row 917 (PREDICTIONS-T-BOOLNOT-LAYER), before row 511's bool_xor, which reads it without the flag.
"""
import re
import sys

I32 = (-(2 ** 31), 2 ** 31 - 1)
RANGES = {'i8': 8, 'i16': 16, 'i32': 32, 'i64': 64}


class Reject(Exception):
    pass


# ---------------------------------------------------------------- parsing (the subset only)
LOC_RE = re.compile(r'^!(\d+)\s*=\s*!DILocation\(line:\s*(\d+),\s*column:\s*(\d+)', re.M)


def parse(text):
    defs = [l for l in text.split('\n') if l.startswith('define ')]
    if len(defs) != 1:
        raise Reject('need exactly one define, found %d' % len(defs))
    d = defs[0]
    hm = re.match(r'define\s+(?:\w+\s+)*?(\w+)\s+@([\w.]+)\(', d)
    if not hm:
        raise Reject('define header')
    ret_ty, fname = hm.group(1), hm.group(2)
    depth, j = 1, hm.end()
    while depth and j < len(d):
        depth += {'(': 1, ')': -1}.get(d[j], 0); j += 1
    params = re.sub(r'\([^()]*\)', '', d[hm.end():j - 1])
    start = text.index(d) + len(d)
    ps = []
    for p in [x.strip() for x in params.split(',') if x.strip()]:
        toks = p.split()
        ty, name = toks[0], toks[-1]
        if not name.startswith('%'):
            raise Reject('unnamed parameter %r' % p)
        ps.append((ty, name[1:]))
    body = text[start:text.index('\n}', start)]
    blocks, cur = [], None
    for raw in body.split('\n'):
        line = raw.split(';', 1)[0].rstrip() if not raw.lstrip().startswith(';') else ''
        if not line.strip():
            continue
        lm = re.match(r'^([\w.]+):', line)
        if lm:
            cur = (lm.group(1), [])
            blocks.append(cur)
            continue
        s = line.strip()
        if s.startswith('#dbg_'):
            continue
        if cur is None:
            cur = ('entry', [])
            blocks.append(cur)
        dm = re.search(r',\s*!dbg\s+!(\d+)', s)
        dbg = dm.group(1) if dm else None
        s = re.sub(r',\s*![\w.]+\s+!\d+', '', s)
        s = re.sub(r',\s*align\s+\d+', '', s)
        cur[1].append((s, dbg))
    locs = {k: (int(l), int(c)) for k, l, c in LOC_RE.findall(text)}
    return fname, ret_ty, ps, blocks, locs


# ---------------------------------------------------------------- the named AST and its de Bruijn printer
# Code: ('ret',o) ('letE',c1,name,c2) ('letOp',op,[o],name,k) ('app',f,x) ('ite',o,c1,c2)
# Opd:  ('var',n) ('int',k) ('bool',b) ('cap',expr) ('prim',p,[o]) ('code',isFix,[names],body) ('pair',a,b) ('fst',a) ('snd',a)
FAULT = ('app', ('int', 0), ('int', 0))


def tup(xs):
    out = ('int', 0)  # the tuple's tail: a unit-like constant
    for x in reversed(xs):
        out = ('pair', x, out)
    return out


def proj(st, k):
    o = st
    for _ in range(k):
        o = ('snd', o)
    return ('fst', o)


def lean_opd(o, sc):
    t = o[0]
    if t == 'var':
        if o[1] not in sc:
            raise Reject('unbound %s (a block would capture: C2 rejects it)' % o[1])
        return '(.var %d)' % sc.index(o[1])
    if t == 'int':
        return '(.const (.int %s))' % (o[1] if o[1] >= 0 else '(%d)' % o[1])
    if t == 'bool':
        return '(.const (.bool %s))' % ('true' if o[1] else 'false')
    if t == 'cap':
        return '(.const (.cap %s))' % o[1]
    if t == 'lean':
        return '(.const (.int %s))' % o[1]
    if t == 'bits':   # O111 item 2 (layer mode): a `bits N` constant, as compiler/VIRC/Lower2.lean writes one
        return '(.const (.bits .w%d (BitVec.ofNat Width.w%d.n %d)))' % (o[1], o[1], o[2])
    if t == 'prim':
        return '(.prim .%s [%s])' % (o[1], ', '.join(lean_opd(a, sc) for a in o[2]))
    if t == 'code':
        return '(.code %s %s)' % ('true' if o[1] else 'false', lean_code(o[3], list(o[2])))
    if t == 'pair':
        return '(.pair %s %s)' % (lean_opd(o[1], sc), lean_opd(o[2], sc))
    if t in ('fst', 'snd'):
        return '(.%s %s)' % (t, lean_opd(o[1], sc))
    raise Reject('bad opd %r' % (o,))


def lean_code(c, sc):
    t = c[0]
    if t == 'ret':
        return '(.ret %s)' % lean_opd(c[1], sc)
    if t == 'letE':
        return '(.letE %s %s)' % (lean_code(c[1], sc), lean_code(c[3], [c[2]] + sc))
    if t == 'letOp':
        op = '(.m %s)' % q_lean(c[1][1]) if isinstance(c[1], tuple) else '.' + c[1]
        return '(.letOp %s [%s] %s)' % (op, ', '.join(lean_opd(a, sc) for a in c[2]), lean_code(c[4], [c[3]] + sc))
    if t == 'app':
        return '(.app %s %s)' % (lean_opd(c[1], sc), lean_opd(c[2], sc))
    if t == 'ite':
        return '(.ite %s %s %s)' % (lean_opd(c[1], sc), lean_code(c[2], sc), lean_code(c[3], sc))
    raise Reject('bad code %r' % (c,))


# ---------------------------------------------------------------- translation
def operand(tok, env):
    tok = tok.strip()
    if re.fullmatch(r'-?\d+', tok):
        return ('int', int(tok))
    if tok in ('true', 'false'):
        return ('bool', tok == 'true')
    if tok.startswith('%'):
        if tok[1:] not in env:
            raise Reject('use of %s with no value in this block (an SSA value live across blocks is outside the subset)' % tok)
        return env[tok[1:]]
    raise Reject('operand %r' % tok)


ICMP = {'slt': lambda a, b: ('prim', 'lt', [a, b]), 'sgt': lambda a, b: ('prim', 'lt', [b, a]),
        'sle': lambda a, b: ('prim', 'le', [a, b]), 'sge': lambda a, b: ('prim', 'le', [b, a]),
        'eq': lambda a, b: ('prim', 'eq', [a, b]), 'ne': lambda a, b: ('prim', 'not', [('prim', 'eq', [a, b])])}


def _ult(a, b):
    # row 501: an UNSIGNED compare over T's SIGNED readings (an iN value v stands for v mod 2^N). a <u b iff a is non-negative and
    # b negative (b's unsigned reading is the larger), or both have one sign and a < b. An atom, built from L1's lt/le/and/or.
    z = ('int', 0)
    nonneg = lambda v: ('prim', 'le', [z, v])
    neg = lambda v: ('prim', 'lt', [v, z])
    same = ('prim', 'or', [('prim', 'and', [neg(a), neg(b)]), ('prim', 'and', [nonneg(a), nonneg(b)])])
    return ('prim', 'or', [('prim', 'and', [nonneg(a), neg(b)]), ('prim', 'and', [same, ('prim', 'lt', [a, b])])])


# ---------------------------------------------------------------- O111 item 2: the fixed-width layer (PREDICTIONS-T-LAYER D1-D9)
# A layer operator q is a tuple: ('bin'|'cmp'|'chk', op, N) · ('zext'|'sext'|'trunc', lo, hi) · ('ofInt'|'toIntS'|'toIntU', N).
# q_lean prints l2/VIRL2/ModInt.lean's MOp; mop_apply mirrors MOp.apply (D9), and is checked against native, never against itself.
def q_lean(q):
    k = q[0]
    if k in ('bin', 'cmp', 'chk'):
        return '(.%s .%s .w%d)' % (k, q[1], q[2])
    if k in ('zext', 'sext', 'trunc'):
        return '(.%s .p%d_%d)' % (k, q[1], q[2])
    if k == 'toIntU':
        return '(.toIntU .w%d)' % q[1]   # Narrow: w8 | w16 | w32
    return '(.%s .w%d)' % (k, q[1])


def _sx(a, n):
    return a - (1 << n) if a >= 1 << (n - 1) else a


def mop_apply(q, vs):
    """('ok', value) | ('fault',) at a §3 condition | ('type',) on an argument of the wrong type or width."""
    k = q[0]

    def bits(v, n):
        return v[2] if v is not None and v[0] == 'bits' and v[1] == n else None
    if k in ('bin', 'cmp', 'chk'):
        o, n = q[1], q[2]
        if len(vs) != 2 or bits(vs[0], n) is None or bits(vs[1], n) is None:
            return ('type',)
        a, b, M = bits(vs[0], n), bits(vs[1], n), 1 << n
        sa, sb = _sx(a, n), _sx(b, n)
        if k == 'bin':
            return ('ok', ('bits', n, {'add': a + b, 'sub': a - b, 'mul': a * b, 'and': a & b, 'or': a | b, 'xor': a ^ b}[o] % M))
        if k == 'cmp':
            return ('ok', ('bool', {'eq': a == b, 'ult': a < b, 'ule': a <= b, 'slt': sa < sb, 'sle': sa <= sb}[o]))
        fits = lambda z: -(1 << (n - 1)) <= z < 1 << (n - 1)
        if o in ('shl', 'lshr', 'ashr'):
            if b >= n:
                return ('fault',)
            return ('ok', ('bits', n, {'shl': a << b, 'lshr': a >> b, 'ashr': sa >> b}[o] % M))
        if o in ('udiv', 'urem'):
            return ('fault',) if b == 0 else ('ok', ('bits', n, a // b if o == 'udiv' else a % b))
        if o in ('sdiv', 'srem'):
            if b == 0 or (a == 1 << (n - 1) and b == M - 1):
                return ('fault',)
            qt = abs(sa) // abs(sb) * (1 if (sa < 0) == (sb < 0) else -1)   # truncation toward zero, as C and x86 idiv
            return ('ok', ('bits', n, (qt if o == 'sdiv' else sa - qt * sb) % M))
        ex = {'addNsw': (fits(sa + sb), a + b), 'subNsw': (fits(sa - sb), a - b), 'mulNsw': (fits(sa * sb), a * b),
              'addNuw': (a + b < M, a + b), 'subNuw': (b <= a, a - b), 'mulNuw': (a * b < M, a * b)}[o]
        return ('ok', ('bits', n, ex[1] % M)) if ex[0] else ('fault',)
    if len(vs) != 1 or vs[0] is None:
        return ('type',)
    v = vs[0]
    if k in ('zext', 'sext'):
        lo, hi = q[1], q[2]
        a = bits(v, lo)
        return ('type',) if a is None else ('ok', ('bits', hi, a if k == 'zext' else _sx(a, lo) % (1 << hi)))
    if k == 'trunc':
        lo, hi = q[1], q[2]
        a = bits(v, hi)
        return ('type',) if a is None else ('ok', ('bits', lo, a % (1 << lo)))
    n = q[1]
    if k == 'ofInt':
        return ('ok', ('bits', n, v[1] % (1 << n))) if v[0] == 'int' else ('type',)
    a = bits(v, n)
    if a is None:
        return ('type',)
    return ('ok', ('int', _sx(a, n) if k == 'toIntS' else a))


ICMP.update({'ult': _ult, 'ugt': lambda a, b: _ult(b, a),
             'ule': lambda a, b: ('prim', 'or', [_ult(a, b), ('prim', 'eq', [a, b])]),
             'uge': lambda a, b: ('prim', 'or', [_ult(b, a), ('prim', 'eq', [a, b])])})


def cap_var(prog, info):
    # row 564 (PREDICTIONS-T-CAPVAR): (i) each cap constant ('cap', 'ARG_n') becomes the Γ₀ VARIABLE ('var', 'CAP_n'); (ii) every
    # memory op whose cap operand is not a variable binds it first: letE (ret opd) cv_k (letOp op [var cv_k, …] …). T's AST is NAMED,
    # so no other operand moves. info['capvar'] lists the caps in first-seen order; lean_file makes them Γ₀.
    caps, k = [], [0]

    def opd(o):
        t = o[0]
        if t == 'cap' and isinstance(o[1], str):
            if o[1] not in caps:
                caps.append(o[1])
            return ('var', 'CAP_' + o[1][4:])
        if t == 'code':
            return ('code', o[1], o[2], code(o[3]))
        if t == 'pair':
            return ('pair', opd(o[1]), opd(o[2]))
        if t in ('fst', 'snd'):
            return (t, opd(o[1]))
        if t == 'prim':
            return ('prim', o[1], [opd(a) for a in o[2]])
        return o

    def code(c):
        t = c[0]
        if t == 'ret':
            return ('ret', opd(c[1]))
        if t == 'letE':
            return ('letE', code(c[1]), c[2], code(c[3]))
        if t == 'letOp':
            args = [opd(a) for a in c[2]]
            rest = code(c[4])
            if c[1] in ('load', 'store', 'free') and args[0][0] != 'var':
                nm = 'cv%d' % k[0]
                k[0] += 1
                return ('letE', ('ret', args[0]), nm, ('letOp', c[1], [('var', nm)] + args[1:], c[3], rest))
            return ('letOp', c[1], args, c[3], rest)
        if t == 'app':
            return ('app', opd(c[1]), opd(c[2]))
        if t == 'ite':
            return ('ite', opd(c[1]), code(c[2]), code(c[3]))
        raise Reject('capvar: no rule for code %r' % (t,))
    out = code(prog)
    return out, dict(info, capvar=caps)


def translate(text, poison=False, layer=False, nodefault=False, movechk=False, movechk_join=False, capvar=False, framecap=False,
              poison_join=False, movechk_formed=False, heapcap=False, outtag=False, gepchain=False, intag=0, retheap=False,
              oneregion=None, ptreq=False, intphi=False, liveload=False, voidret=False, boolnot=False):
    # voidret, boolnot (row 910, PREDICTIONS-T-VOIDNOT): two opt-in rules for a C function's MECHANICAL refusals, each off by default
    # (every other output unchanged). voidret: `ret void` is read as `ret i32 0`, the S1 stand-in's reading taken by T instead of by
    # a source edit; DECLARED DEVIATION, named wherever a result is cited: the term returns 0, a value the C caller never sees.
    # boolnot: outside layer mode, `%x = xor i1 A, true` (clang -O0's form of a C `!` whose value is used, e.g. an operand of `&&`)
    # binds %x to L1's `not A`; any other `xor i1` stays refused there. Row 917 (PREDICTIONS-T-BOOLNOT-LAYER): in layer mode too,
    # before row 511's bool_xor (which reads every i1 and/or/xor without the flag); any other i1 xor is row 511's there.
    # info['voidret'] / info['boolnot'] count the source lines each rule reads, named only when that count is not 0.
    # liveload (row 837, PREDICTIONS-T-LIVELOAD, B4): a LOAD from a promoted slot read in a later block is bound at that block's
    # entry to the slot's state value, when no store to the slot can come between on a path that does not re-run the load;
    # otherwise refused, naming live-load and the store. Off by default: every other output unchanged.
    # row 836 (PREDICTIONS-T-DNRULES; PRICE-MUSL-DNEXPAND §2, route (B)): three opt-in rules, each off by default (every other
    # output unchanged). oneregion 'BASE:P1,P2' (B1): the pointer parameters P1, P2 point INTO BASE's region, each entering as
    # (BASE's cap, ARG_Pi), an Int offset; the caller's contract 0 <= ARG_Pi <= BASE's length is ASSUMED and named in the header.
    # ptreq (B2): `icmp eq|ne ptr` of two pointers in ONE region is the equality of their offsets; across two regions, refused.
    # intphi (B3): an iN phi is a state slot as row 516's i1 phi is, its incoming values at its width.
    # intag (row 816, PREDICTIONS-T-INTAG, PRICE-SUDO-SETCMND-B §3 IN-TAG; the helm's CONCUR @130,049,419): K = intag > 0 caller
    # string regions s1..sK. A pointer LOADED FROM DATA (a region cell, not a slot) is an Int TAG: 0 is NULL, j names s_j. A ptr
    # slot whose base store is such a pointer is a TAGGED slot (its tag and, if it moves, its offset are Int state components);
    # a load through a tagged pointer dispatches K ways, and tag 0 or a tag past K faults by a load at -1 (no FAULT constant).
    # DECLARED DEVIATION, stated wherever a result is cited: the caller's pointer array holds tags, not addresses (at x86 too).
    # Off (0) by default: every other output is unchanged.
    # gepchain (row 788, A30): a GEP of a GEP composes its offsets, and the INTERMEDIATE pointer is probed at (cap, o1 - 1) when
    # o1 != 0 (row 737's probe, row 558's joined form), so an intermediate outside [0, R] faults (C's one-past-the-end rule) even
    # when the final index brings the access back in range. Off by default: refuter probe A6 refuses the fold without it.
    # outtag (row 787, PRICE-CARES-WHOLE G5, B-narrow): a `store ptr` of null, or of a heap-cap base at offset 0, through a pointer
    # PARAMETER writes an int TAG into that parameter's cell (0 null, 1 + the heap region's index in info['heapcap']), so an
    # out-parameter (c-ares' `*bufp`) is in the term; any other pointer written through a parameter is refused. Off by default.
    # heapcap (row 786, PRICE-CARES-WHOLE route H, the frame route's twin; row 785: in any block on NO cycle, so it runs at most once,
    # first written as the entry block only): a `malloc` result is a region whose cap the
    # CALLER provides, its state slot seeded with ARG_<name> (a Γ₀ variable under capvar), as framecap's array is. `free` of it (at
    # offset 0) emits nothing; a null test of it folds as C2's. TRUSTED, stated wherever a result is cited: the allocator returns a
    # fresh, disjoint region of the size asked (named in info['heapcap']); the NULL path is outside the contract; a use after
    # `free` is NOT checked. Off by default: every other output is unchanged.
    # movechk_formed (row 737, PREDICTIONS-T-MOVEFORM): a pointer FORMED in registers (a gep result) that escapes by a ptrtoint, a
    # `ret ptr` or a null compare is probed at (cap, o - 1) when its offset o != 0, the store probe's statement. Independent of
    # movechk (a hardened intake passes both). Off by default: every other output is unchanged (tools/t_unchanged.py).
    # poison_join (row 730, PREDICTIONS-T-POISONJOIN): poison's range test as a STATEMENT, row 558's form, so the term carries no
    # FAULT (the S2-B checker's one obstacle to a poisoned term, PRICE-T-TRUST ADDENDUM 2). It implies poison. Off by default.
    # capvar (row 564, PREDICTIONS-T-CAPVAR): every cap enters as a Γ₀ VARIABLE and every memory op's cap operand is a variable, the
    # shape S2's compiler lowers (CENSUS-S2B). Off by default: every other output is unchanged.
    # framecap (row 593, PREDICTIONS-T-FRAMECAP; DESIGN-ALLOC route (B)): an entry-block array is a slot of the callee's FRAME, so it
    # is a caller-provided region: no alloc, no free, its state slot seeded with the cap constant ARG_<array> (a Γ₀ variable under
    # capvar). Off by default: every other output is unchanged (tools/t_unchanged.py).
    prog, info, table = _translate(text, poison, layer, nodefault, movechk, movechk_join, framecap, poison_join, movechk_formed,
                                   heapcap, outtag, gepchain, intag, retheap, oneregion, ptreq, intphi, liveload, voidret, boolnot)
    if capvar:
        prog, info = cap_var(prog, info)
    return prog, info, table


def _translate(text, poison=False, layer=False, nodefault=False, movechk=False, movechk_join=False, framecap=False,
               poison_join=False, movechk_formed=False, heapcap=False, outtag=False, gepchain=False, intag=0, retheap=False,
               oneregion=None, ptreq=False, intphi=False, liveload=False, voidret=False, boolnot=False):
    # movechk_join (row 558, PREDICTIONS-T-MOVECHK-DUP): movechk's probe as `letE (ite (o' = 0) (ret 0) (load; ret 0)) rest`, so the
    # rest is not copied at each probe. It implies movechk. Off by default: every other output is unchanged.
    movechk = movechk or movechk_join
    # poison_join (row 730): implies poison; see pz_test below.
    poison = poison or poison_join

    def pz_test(cap, v, x, rest):
        # the poisoned-value test before `rest`. Plain poison: `ite (0 <= v <= 255) rest FAULT` (row 474). poison_join (row 730):
        # `letE (ite (0 <= v <= 255) (ret 0) (load [cap, -1]; ret 0)) rest`: typable, it faults by the load (offset -1 is in no
        # region), and the rest is not copied.
        cond = ('prim', 'and', [('prim', 'le', [('int', 0), v]), ('prim', 'le', [v, ('int', 255)])])
        if poison_join:
            return ('letE', ('ite', cond, ('ret', ('int', 0)),
                             ('letOp', 'load', [cap, ('int', -1)], 'pzl_' + x, ('ret', ('int', 0)))), 'pzj_' + x, rest)
        return ('ite', cond, rest, FAULT)
    # movechk (row 536, PREDICTIONS-T-MOVECHK): a store into a MOVING slot (row 531's C1) probes its new offset; see the store below.
    # Off by default: the default term is unchanged.
    # nodefault (row 517, PREDICTIONS-TYPED-PROBE): the dispatcher's tag chain ends with the LAST block's body instead of the
    # canonical fault, so the term has no constant-headed app (row 515's ⊢₂ obstacle). Tags are T's own constants, so every reachable
    # tag runs the same block. Off by default: the default term is unchanged.
    # layer (O111 item 2, PREDICTIONS-T-LAYER): an iN value is a VIR `bits N` (D1); parameters enter by `ofInt N` before the
    # dispatcher (D2); cells stay `int`, written by `toInt_u N` (N <= 32) or `toInt_s 64` and read by `ofInt N` (D3); a GEP index is
    # read by `toInt_s N` (D4); arithmetic, compares and casts are layer operators (D5-D7). Off by default: the default term is
    # unchanged, so the spike's frozen files are reproduced by this same tool (D8).
    # poison (row 474, uninitialised i8 cells): after an i8 array's alloc, every cell is set to -1 (outside 0..255, so never a C
    # value); after every i8 load, the loaded value is range-checked and an out-of-range value FAULTS. A read of a cell no store
    # reached then faults instead of reading L2's zero-fill. Off by default: the default term is unchanged.
    fname, ret_ty, params, blocks, locs = parse(text)
    # row 910 (voidret, boolnot): the source lines each rule reads, counted from the parsed blocks (each line is read once there)
    BOOLNOT_RE = r'%([\w.]+) = xor i1 (\S+), true$'
    n_voidret = n_boolnot = 0
    for _, ins_ in blocks:
        for k_, (s_, d_) in enumerate(ins_):
            if voidret and s_ == 'ret void':
                ins_[k_] = ('ret i32 0', d_)
                n_voidret += 1
            if boolnot and re.match(BOOLNOT_RE, s_):   # row 917: in layer mode too
                n_boolnot += 1
    # row 557 (PREDICTIONS-T-GLOBAL): a CONSTANT array global the body names as `ptr @G` is a trailing READ-ONLY pointer parameter
    # %G: one more region, its cap one more argument. Its initializer is emitted (as T writes an iK cell, toInt_u K) and named in the
    # header (C3). A store into it, a mutable global, and a name clash are REFUSED. A body naming no global is unchanged.
    gdefs = {m_.group(1): m_.groups()[1:] for m_ in re.finditer(
        r'^@([\w.]+) = (?:internal |private )?(?:unnamed_addr )?(constant|global) \[(\d+) x (i\d+)\] \[(.*?)\](?:,|$)', text, re.M)}
    readonly, globals_init = [], []
    for g in [g_ for lab_, ins_ in blocks for s_, _ in ins_ for g_ in re.findall(r'ptr @([\w.]+)', s_)]:
        if g in readonly or g not in gdefs:
            continue
        kind, gn, gty, ginit = gdefs[g]
        if kind != 'constant':
            raise Reject('global @%s is not constant (a read-only global table is the subset)' % g)
        if any(n == g for _, n in params) or any(re.search(r'%' + re.escape(g) + r'(?![\w.])', s_) for _, ins_ in blocks for s_, _ in ins_):
            raise Reject('global @%s clashes with a name in the function' % g)
        vals = [int(v_) % (1 << int(gty[1:])) for t_, v_ in re.findall(r'(i\d+) (-?\d+)', ginit) if t_ == gty]
        if len(vals) != int(gn):
            raise Reject('global @%s: %d initializer cells for [%s x %s]' % (g, len(vals), gn, gty))
        readonly.append(g)
        globals_init.append((g, gty, vals))
        params = params + [('ptr', g)]
        blocks = [(lab_, [(s_.replace('ptr @' + g, 'ptr %' + g), d_) for s_, d_ in ins_]) for lab_, ins_ in blocks]
    # row 836 B1 (PREDICTIONS-T-DNRULES): oneregion 'BASE:P1,P2' declares that the pointer parameters P1, P2 point INTO BASE's
    # region (musl __dn_expand's base, end, src). Each Pi is no region of its own: it enters as (BASE's cap, ARG_Pi), an Int OFFSET
    # carried in the state ('poff', last in the layout). The caller's contract 0 <= ARG_Pi <= BASE's length is ASSUMED, named in
    # the info and the Lean header (as C2's non-null is), never checked by T. Off (None) by default: every other output unchanged.
    obase, shared = None, []
    if oneregion:
        obase, _, rest_ = str(oneregion).partition(':')
        shared = [x_ for x_ in rest_.split(',') if x_]
        pnames = [n for t, n in params if t == 'ptr' and n not in readonly]
        if obase not in pnames:
            raise Reject('one-region: the base %r is not a pointer parameter (%s)' % (obase, oneregion))
        if not shared or any(x_ not in pnames for x_ in shared):
            raise Reject('one-region: %r names a shared pointer that is not a pointer parameter' % (oneregion,))
        if obase in shared or len(set(shared)) != len(shared):
            raise Reject('one-region: %r names the base as shared, or a name twice' % (oneregion,))
    labels = [b[0] for b in blocks]
    tag = {l: i for i, l in enumerate(labels)}
    entry_instrs = blocks[0][1]
    # scalar slots and array allocas: allocas must all sit in the entry block (clang -O0 does that)
    slots, arrays, slot_ty, arr_ty = [], [], {}, {}
    for lab, ins in blocks:
        for s, _ in ins:
            m = re.match(r'%([\w.]+) = alloca (.+)$', s)
            if m:
                if lab != labels[0]:
                    raise Reject('alloca outside the entry block')
                ty = m.group(2).strip()
                am = re.fullmatch(r'\[(\d+) x (i\d+)\]', ty)
                if am:
                    arrays.append((m.group(1), int(am.group(1))))
                    arr_ty[m.group(1)] = am.group(2)
                elif ty in RANGES or ty == 'ptr':
                    slots.append(m.group(1)); slot_ty[m.group(1)] = ty
                else:
                    raise Reject('alloca of %s' % ty)
    # escape check: a scalar slot is used only as the pointer operand of load/store
    for lab, ins in blocks:
        for s, _ in ins:
            for sl in slots:
                for occ in re.finditer(r'%' + re.escape(sl) + r'(?![\w.])', s):
                    pre = s[:occ.start()]
                    if s.startswith('%' + sl + ' = alloca'):
                        continue
                    if re.search(r'(load [^,]+, ptr|store [^,]+ [^,]+, ptr) $', pre):
                        continue
                    raise Reject('scalar slot %%%s escapes in: %s' % (sl, s))
    ptr_params = [n for t, n in params if t == 'ptr' and n not in shared]   # row 836 B1: a shared pointer is not a region
    val_params = [n for t, n in params if t != 'ptr']
    for t, n in params:
        if t != 'ptr' and t not in RANGES:
            raise Reject('parameter type %s' % t)
    int_slots = [s for s in slots if slot_ty[s] != 'ptr']
    # row 470: MUST-DEFINE. A promoted slot may be read only where a store to it reaches on EVERY path (forward dataflow,
    # intersection over predecessors, entry = nothing defined). A read that fails it is REJECTED: passing the placeholder would mask
    # an uninitialised-read bug in the C source.
    succ, stores_in = {}, {}
    for lab, ins in blocks:
        succ[lab] = []
        stores_in[lab] = set()
        for s_, _ in ins:
            for t in re.findall(r'label %([\w.]+)', s_):
                succ[lab].append(t)
            sm = re.match(r'store \S+ \S+, ptr %([\w.]+)$', s_)
            if sm and sm.group(1) in slots:
                stores_in[lab].add(sm.group(1))
    preds = {lab: [q for q in labels if lab in succ[q]] for lab in labels}
    every = set(slots)
    din = {lab: (set() if lab == labels[0] else set(every)) for lab in labels}
    changed = True
    while changed:
        changed = False
        for lab in labels[1:]:
            new = set(every)
            for q in preds[lab]:
                new &= din[q] | stores_in[q]
            if not preds[lab]:
                new = set(every)
            if new != din[lab]:
                din[lab], changed = new, True
    for lab, ins in blocks:
        defined = set(din[lab])
        for s_, _ in ins:
            sm = re.match(r'store \S+ \S+, ptr %([\w.]+)$', s_)
            if sm and sm.group(1) in slots:
                defined.add(sm.group(1))
            lm = re.match(r'%[\w.]+ = load \S+, ptr %([\w.]+)$', s_)
            if lm and lm.group(1) in slots and lm.group(1) not in defined:
                raise Reject('read of slot %%%s in block %s, which is undefined on some path into it' % (lm.group(1), lab))
    ptr_slots = [s for s in slots if slot_ty[s] == 'ptr']
    # row 542 G8 (PREDICTIONS-T-SUDO): a ptr slot that receives `store ptr null` is NULLABLE: one bool state component (its flag),
    # last in the layout. A load from it is a nullable pointer whose only accepted use is `ret`; every other use is refused.
    nullable = []
    for lab, ins in blocks:
        for s_, _ in ins:
            nm_ = re.match(r'store ptr null, ptr %([\w.]+)$', s_)
            if nm_ and nm_.group(1) in ptr_slots and nm_.group(1) not in nullable:
                nullable.append(nm_.group(1))   # G8's guard line (TS6's M-G8 undoes it)
    heaps = []   # row 786 (heapcap): (name, size token) of each malloc; empty without the flag

    def on_cycle(lab0):   # row 785's finding (A27b): a block that can run twice; a malloc there would get ONE caller region twice
        seen, todo = set(), list(succ.get(lab0, []))
        while todo:
            x = todo.pop()
            if x == lab0:
                return True
            if x not in seen:
                seen.add(x)
                todo.extend(succ.get(x, []))
        return False
    if heapcap:
        for lab, ins in blocks:
            for s_, _ in ins:
                hm_ = re.match(r'%([\w.]+) = call (?:noalias )?ptr @malloc\(i64 (?:noundef )?(\S+)\)(?: #\d+)?$', s_)
                if hm_:
                    if on_cycle(lab):
                        raise Reject('malloc in block %s, which is on a cycle (heapcap: one call, one caller region): %s' % (lab, s_))
                    heaps.append([hm_.group(1), hm_.group(2)])
    heap_names = [h for h, _ in heaps]
    frees = [s_ for _, ins_ in blocks for s_, _ in ins_ if s_.startswith('call void @free(')]   # row 817: retheap's refusal
    outtag_regions = []   # row 787 (outtag): the pointer parameters a tag was written through, in program order
    chained = []          # row 788 (gepchain): the GEPs whose base was itself a formed pointer, in program order
    regions = ptr_params + [a for a, _ in arrays] + heap_names
    K = int(intag)   # row 816 (intag): the caller's string regions s1..sK; INTAG is the pseudo-region a tagged pointer reads
    INTAG = '#in-tag'
    tag_regions = ['s%d' % j for j in range(1, K + 1)]
    dataload, tagged, tag_cells = set(), [], []   # ptr loads from data; tagged slots; the regions whose cells hold tags
    if K:
        for r_ in tag_regions:
            if r_ in regions or r_ in slots or any(re.search(r'%' + r_ + r'(?![\w.])', s_) for _, ins_ in blocks for s_, _ in ins_):
                raise Reject('in-tag: the string region name %s clashes with a name in the function' % r_)
        for lab, ins in blocks:
            for s_, _ in ins:
                dl_ = re.match(r'%([\w.]+) = load ptr, ptr %([\w.]+)$', s_)
                if dl_ and dl_.group(2) not in slots:
                    dataload.add(dl_.group(1))
        regions = regions + tag_regions   # their caps ride in the state (the dispatcher is closed), seeded with ARG_sj
    # row 531 (PREDICTIONS-T-ADLER C1): a ptr slot that stores a gep of ITS OWN loaded pointer (`buf++`, `buf += 16`) is MOVING: it
    # still holds one region, and its OFFSET is a state component. Only that shape: any other non-base store is refused as before.
    ld_slot, gep_base = {}, {}
    for lab, ins in blocks:
        for s_, _ in ins:
            lm_ = re.match(r'%([\w.]+) = load ptr, ptr %([\w.]+)$', s_)
            if lm_ and lm_.group(2) in ptr_slots:
                ld_slot[lm_.group(1)] = lm_.group(2)
            gm_ = re.match(r'%([\w.]+) = getelementptr inbounds (?:nuw )?\S+, ptr %([\w.]+), ', s_)
            if gm_:
                gep_base[gm_.group(1)] = gm_.group(2)

    def self_move(v, slot):
        return ld_slot.get(gep_base.get(v)) == slot

    def copy_of(v):   # row 535 C4 (PREDICTIONS-T-STRLCPY): a pointer LOADED from a ptr slot (`q = p`); the slot it came from
        return ld_slot.get(v)

    def cross_move(v):   # row 708 (PREDICTIONS-T-CROSSMOVE): a gep of a ptr slot's loaded pointer (`name = p + 1`); that slot
        return ld_slot.get(gep_base.get(v))
    moving = []
    for lab, ins in blocks:
        for s_, _ in ins:
            sm_ = re.match(r'store ptr %([\w.]+), ptr %([\w.]+)$', s_)
            if sm_ and sm_.group(2) in ptr_slots and (self_move(sm_.group(1), sm_.group(2)) or copy_of(sm_.group(1))
                                                      or cross_move(sm_.group(1)) or sm_.group(1) in shared) and sm_.group(2) not in moving:
                # row 836 B1: a slot that receives a shared pointer holds BASE's region at an offset, a moving slot's form
                moving.append(sm_.group(2))
    slot_ptrs = set()   # SSA names loaded from a MOVING slot: a gep on one of them is one index from (region, offset), not a GEP of a GEP
    assumed_nonnull = []   # row 531 Add. 1: every null compare T folded (C2), named in the info and the GENERATED header
    # row 516 (PREDICTIONS-T-PHI): an `i1` phi (clang -O0's short-circuit merge) is a STATE slot, last in the layout, written by
    # each incoming edge's jump from that predecessor's operand. No phi, no slot: a phi-free term is unchanged.
    phi_in = {}         # (block, phi name) -> {predecessor: operand token}
    phi_ty = {}         # row 836 B3: phi name -> its type (i1, or iN under intphi)
    for lab, ins in blocks:
        for s_, _ in ins:
            pm = re.match(r'%([\w.]+) = phi (i1|i8|i16|i32|i64) (.+)$', s_)
            if pm and (pm.group(2) == 'i1' or intphi):   # row 836 B3 (intphi): an iN phi takes the same slot form at its width
                phi_in[(lab, pm.group(1))] = {p: v for v, p in re.findall(r'\[ (\S+), %([\w.]+) \]', pm.group(3))}
                phi_ty[pm.group(1)] = pm.group(2)
    layout = [('param', n) for n in val_params] + [('slot', s) for s in int_slots] + [('off', s) for s in moving] + \
        [('cap', r) for r in regions] + [('phi', n) for _, n in phi_in] + [('nul', s) for s in nullable]
    region_ty = {a: None for a in ptr_params}   # row 474: ONE element type per region (no punning)
    deferred_i8 = []    # row 542 G6a: (region, instr) for a pointer difference met before its region's type was fixed
    ret_region = {}     # row 542 G7: the one region a returned pointer points into
    region_ty.update(arr_ty)

    def elem_ok(r, ty, what):
        if region_ty.get(r) is None:
            region_ty[r] = ty
        elif region_ty[r] != ty:
            raise Reject('%s: %s on a region of %s (one element type per region; width and scale must match)' % (what, ty, region_ty[r]))
    pslot_region = {}   # a promoted ptr slot holds one region's base, fixed for the whole function: a PRE-PASS, so no block order matters
    copies = []         # row 535 C4: (slot, the slot it copies)
    for lab, ins in blocks:
        for s_, _ in ins:
            sm = re.match(r'store ptr %([\w.]+), ptr %([\w.]+)$', s_)
            if sm and sm.group(2) in ptr_slots:
                r = sm.group(1)
                if sm.group(2) in moving and self_move(r, sm.group(2)):
                    continue   # row 531 C1: a move of the slot's own pointer; its region is the base store's
                if sm.group(2) in moving and copy_of(r):
                    copies.append((sm.group(2), copy_of(r)))
                    continue   # row 535 C4: its region is the source slot's, resolved below
                if sm.group(2) in moving and cross_move(r):
                    copies.append((sm.group(2), cross_move(r)))
                    continue   # row 708: a cross move's region is its source slot's, as a copy's is
                if r in shared:   # row 836 B1: a shared parameter's slot holds BASE's region (its offset is a state component)
                    if pslot_region.setdefault(sm.group(2), obase) != obase:
                        raise Reject('ptr slot %s holds two regions' % sm.group(2))
                    continue
                if K and r in dataload:   # row 816 (intag): the slot holds a TAG; its pseudo-region is INTAG
                    if sm.group(2) in nullable:
                        raise Reject('in-tag: slot %s is both nullable and tagged' % sm.group(2))
                    if sm.group(2) not in tagged:
                        tagged.append(sm.group(2))
                    if pslot_region.setdefault(sm.group(2), INTAG) != INTAG:
                        raise Reject('ptr slot %s holds two regions' % sm.group(2))
                    continue
                if r not in regions:
                    raise Reject('ptr slot %s holds %s, which is not a region base' % (sm.group(2), r))
                if pslot_region.setdefault(sm.group(2), r) != r:
                    raise Reject('ptr slot %s holds two regions' % sm.group(2))
    for _ in copies:   # row 535 C4: a copy takes its source's one region (a chain of copies resolves in at most len(copies) rounds)
        for d_, c_ in copies:
            if c_ in pslot_region and pslot_region.setdefault(d_, pslot_region[c_]) != pslot_region[c_]:
                raise Reject('ptr slot %s holds two regions' % d_)
    for d_, c_ in copies:
        if c_ not in pslot_region:
            raise Reject('ptr slot %s copies %s, whose region is unknown' % (d_, c_))
        if pslot_region[c_] == INTAG and K:   # row 816: a copy or cross move of a tagged slot is outside the rule
            raise Reject('in-tag: ptr slot %s copies the tagged slot %s' % (d_, c_))
    if tagged and any(pslot_region.get(s_) != INTAG for s_ in tagged):
        raise Reject('in-tag: a tagged slot also holds a region pointer: %s' % [s_ for s_ in tagged if pslot_region.get(s_) != INTAG])
    layout.extend(('tag', s_) for s_ in tagged)   # row 816: each tagged slot's tag, an Int, last in the layout (none: unchanged)
    layout.extend(('poff', p_) for p_ in shared)   # row 836 B1: each shared pointer's Int offset into BASE, last (none: unchanged)

    def tdisp(st, t, o, nm):
        # row 816 (intag): the K-way read through a tagged pointer (tag t, offset o). Tag j in 1..K loads (s_j's cap, o); any
        # other tag (0 is NULL) loads (s1's cap, -1), which faults (offset -1 is in no region): poison_join's form, no FAULT.
        out = ('letOp', 'load', [st['cap']['s1'], ('int', -1)], nm + '_f', ('ret', ('var', nm + '_f')))
        for j in reversed(range(1, K + 1)):
            out = ('ite', ('prim', 'eq', [t, ('int', j)]),
                   ('letOp', 'load', [st['cap']['s%d' % j], o], '%s_%d' % (nm, j), ('ret', ('var', '%s_%d' % (nm, j)))), out)
        return out
    promoted_undef = set()
    probed = []         # row 538: the slots a --movechk probe was emitted for (self and cross moves; a copy is never probed)
    formed = set()      # row 737: the SSA names a getelementptr defines (a pointer formed in registers, never itself stored)
    fprobed = []        # row 737: the formed pointers a --movechk-formed probe was emitted for, at their escape

    def fprobe(name, pv, i, lab, st, rest):
        # row 737 (PREDICTIONS-T-MOVEFORM): a pointer FORMED in registers that escapes by a ptrtoint, a `ret ptr` or a null compare
        # is probed at (cap, o - 1) when o != 0, so a formed offset outside [0, R] faults (C's one-past-the-end rule): the store
        # probe's two forms (row 536; row 558's statement under movechk_join). A pointer loaded from a slot is not FORMED here: its
        # offset was probed at its store under movechk. Every other output is unchanged.
        if not movechk_formed or name not in formed or pv[0] != 'ptr' or pv[2] == ('int', 0):
            return rest
        o2, lab_ = pv[2], 'mf%d_%s' % (i, lab.replace('.', '_'))
        if name not in fprobed:
            fprobed.append(name)
        ld = ('letOp', 'load', [st['cap'][pv[1]], ('prim', 'sub', [o2, ('int', 1)])], lab_)
        if movechk_join:
            return ('letE', ('ite', ('prim', 'eq', [o2, ('int', 0)]), ('ret', ('int', 0)), ld + (('ret', ('int', 0)),)),
                    'pj_' + lab_, rest)
        return ('ite', ('prim', 'eq', [o2, ('int', 0)]), rest, ld + (rest,))

    def gc_wrap(pv, i, lab, st, rest):
        # row 788 (gepchain): the INTERMEDIATE pointer of a GEP of a GEP, probed at (cap, o1 - 1) when o1 != 0, in row 558's joined
        # form (one copy of the rest): an intermediate outside [0, R] faults, whatever the final index
        o1, lab_ = pv[2], 'gc%d_%s' % (i, lab.replace('.', '_'))
        ld = ('letOp', 'load', [st['cap'][pv[1]], ('prim', 'sub', [o1, ('int', 1)])], lab_, ('ret', ('int', 0)))
        return ('letE', ('ite', ('prim', 'eq', [o1, ('int', 0)]), ('ret', ('int', 0)), ld), 'pj_' + lab_, rest)
    table = []          # (path, line, col, instr)

    def jump(target, st, src=None, env=None):
        vals = []
        for kind, n in layout:
            if kind == 'phi':   # row 516: the target's own phi takes this edge's incoming value; any other phi passes through
                inc = phi_in.get((target, n))
                if inc is not None and src not in inc:
                    raise Reject('phi %%%s in %s has no incoming value from %s' % (n, target, src))
                if inc is not None and phi_ty.get(n) != 'i1':   # row 836 B3: an iN phi's incoming value, at its width in layer mode
                    tok_ = inc[src]
                    vals.append(lop(tok_, phi_ty[n], env) if layer else val(operand(tok_, env)))
                    continue
                vals.append(val(operand(inc[src], env)) if inc is not None else st['phi'][n])
            elif kind == 'param':
                vals.append(st['param'][n])
            elif kind == 'slot':
                v = st['slot'].get(n)
                if v is None:
                    promoted_undef.add((target, n)); v = zero_of(n)
                vals.append(v)
            elif kind == 'off':   # row 531 C1: a moving slot's offset; 0 before its base store (its load is refused until then)
                v = st['off'].get(n)
                if v is None:
                    promoted_undef.add((target, n)); v = ('int', 0)
                vals.append(v)
            elif kind == 'nul':   # row 542 G8: a nullable slot's flag; false before any store (its load is refused until then)
                v = st['nul'].get(n)
                vals.append(('bool', False) if v is None else v)
            elif kind == 'tag':   # row 816: a tagged slot's tag; 0 (NULL) before its base store (its load is refused until then)
                v = st['tag'].get(n)
                if v is None:
                    promoted_undef.add((target, n)); v = ('int', 0)
                vals.append(v)
            elif kind == 'poff':   # row 836 B1: a shared pointer's offset, fixed for the whole run (it passes through)
                vals.append(st['poff'][n])
            else:
                vals.append(st['cap'][n])
        return ('app', ('var', 'self'), ('pair', ('int', tag[target]), tup(vals)))

    def block(lab, ins):
        st = {'param': {}, 'slot': {}, 'cap': {}, 'phi': {}, 'off': {}, 'nul': {}, 'tag': {}, 'poff': {}}
        S = ('snd', ('var', 'x'))
        for k, (kind, n) in enumerate(layout):
            st[kind if kind != 'param' else 'param'][n] = proj(S, k)
        if lab == labels[0]:
            for n in int_slots:
                st['slot'][n] = None   # an entry slot has no value until stored (the state's 0 is a placeholder)
            for n in moving:
                st['off'][n] = None    # row 531 C1: likewise a moving slot's offset, until its base store
            for n in nullable:
                st['nul'][n] = None    # row 542 G8: likewise a nullable slot's flag
            for n in tagged:
                st['tag'][n] = None    # row 816: likewise a tagged slot's tag
        env = {}
        for n in val_params:
            env[n] = st['param'][n]
        for r in ptr_params:
            env[r] = ('ptr', r, ('int', 0))
        for r in shared:   # row 836 B1: (BASE's region, the shared pointer's offset from the state)
            env[r] = ('ptr', obase, st['poff'][r])
        for a, _ in arrays:
            env[a] = ('ptr', a, ('int', 0))
        for h in heap_names:   # row 786: a malloc result names its region, as an array's alloca does
            env[h] = ('ptr', h, ('int', 0))
        for (b, n) in phi_in:   # row 516: this block's phis read their slot (the incoming edge wrote it)
            if b == lab:
                env[n] = st['phi'][n]
        for x_, slot_, bad_ in livein.get(lab, []):   # row 837 B4: a live slot load, bound from this block's entry state
            if bad_:
                raise Reject(bad_)
            if slot_ty[slot_] == 'ptr':
                o_ = st['off'][slot_] if slot_ in moving else ('int', 0)
                if slot_ in moving:
                    slot_ptrs.add(x_)
                env[x_] = ('ptr', pslot_region[slot_], o_)
            else:
                v_ = st['slot'][slot_]
                if v_ is None:
                    raise Reject('live-load: slot %%%s has no value at the entry of %s' % (slot_, lab))
                env[x_] = v_
            liveload_info.append((x_, slot_, lab))
        return go(ins, 0, env, st, lab)

    def val(o):
        if o[0] in ('ptr', 'ptrint', 'nptr', 'tptr'):   # row 535 C5: a ptrtoint value has no other use; row 542 G8: nor a nullable
            # one; row 816: nor a tagged one
            raise Reject('a pointer used as a value')
        return o

    def zero_of(n):
        """A placeholder for a slot with no value yet: `bits N` 0 in layer mode, so the state keeps one type (D1)."""
        return ('bits', RANGES[slot_ty[n]], 0) if layer and slot_ty.get(n) in RANGES else ('int', 0)

    def lop(tok, ty, env):
        """Layer mode: an operand at integer type ty; a literal becomes a `bits N` constant, reduced mod 2^N."""
        o = operand(tok, env)
        if o[0] == 'int':
            if ty not in RANGES:
                raise Reject('an integer constant at %s' % ty)
            return ('bits', RANGES[ty], o[1] % (1 << RANGES[ty]))
        return val(o)

    def bool_xor(A, B):
        """Row 511: a != b on bools, from L1's and/or/not (its `eq` is int-only)."""
        return ('prim', 'or', [('prim', 'and', [A, ('prim', 'not', [B])]), ('prim', 'and', [('prim', 'not', [A]), B])])

    ICMP_L = {'eq': ('eq', False), 'ne': ('eq', False), 'ult': ('ult', False), 'ule': ('ule', False), 'ugt': ('ult', True),
              'uge': ('ule', True), 'slt': ('slt', False), 'sle': ('sle', False), 'sgt': ('slt', True), 'sge': ('sle', True)}

    def go_layer(s, ins, i, env, st, lab):
        """Layer mode's instructions (D3-D7). None = not a layer form here; the default handlers take it."""
        def nxt(env2, st2=None):
            return go(ins, i + 1, env2, st if st2 is None else st2, lab)
        m = re.match(r'store (i\d+) (\S+), ptr %([\w.]+)$', s)
        if m:
            ty, v, p = m.groups()
            if ty not in RANGES:
                raise Reject('store of %s' % ty)
            if p in slots:
                return nxt(env, dict(st, slot=dict(st['slot'], **{p: lop(v, ty, env)})))
            pv = operand('%' + p, env)
            if pv[0] != 'ptr':
                raise Reject('store through a non-pointer')
            if pv[1] in readonly:   # row 557 TG5
                raise Reject('a store into the read-only global @%s' % pv[1])
            elem_ok(pv[1], ty, 'access width')
            n, o = RANGES[ty], lop(v, ty, env)
            nm = 'st%d_%s' % (i, lab.replace('.', '_'))
            if o[0] == 'bits':   # a constant: its cell value directly (D3's reading of it)
                return ('letOp', 'store', [st['cap'][pv[1]], pv[2], ('int', o[2] if n <= 32 else _sx(o[2], n))], nm, nxt(env))
            cv = nm + '_c'
            q = ('toIntU', n) if n <= 32 else ('toIntS', n)
            return ('letOp', ('m', q), [o], cv,
                    ('letOp', 'store', [st['cap'][pv[1]], pv[2], ('var', cv)], nm, nxt(env)))
        m = re.match(r'%([\w.]+) = load (i\d+), ptr %([\w.]+)$', s)
        if m:
            x, ty, p = m.groups()
            if ty not in RANGES:
                raise Reject('load of %s' % ty)
            if p in slots:
                return None   # a promoted slot's value is already a `bits N` in the state
            pv = operand('%' + p, env)
            if pv[0] != 'ptr':
                raise Reject('load through a non-pointer')
            elem_ok(pv[1], ty, 'access width')
            raw = x + '_raw'
            rest = ('letOp', ('m', ('ofInt', RANGES[ty])), [('var', raw)], x, nxt(dict(env, **{x: ('var', x)})))
            if poison and ty == 'i8':
                rest = pz_test(st['cap'][pv[1]], ('var', raw), raw, rest)
            return ('letOp', 'load', [st['cap'][pv[1]], pv[2]], raw, rest)
        m = re.match(r'%([\w.]+) = icmp (\w+) (i\d+) (\S+), (\S+)$', s)
        if m:
            x, pred, ty, a, b = m.groups()
            if ty == 'i1' and pred in ('eq', 'ne'):   # row 511: bools compare by and/or/not (L1's `eq` is int-only)
                d = bool_xor(val(operand(a, env)), val(operand(b, env)))
                return nxt(dict(env, **{x: d if pred == 'ne' else ('prim', 'not', [d])}))
            if ty not in RANGES or pred not in ICMP_L:
                raise Reject('icmp %s %s' % (pred, ty))
            o, swap = ICMP_L[pred]
            A, B = lop(a, ty, env), lop(b, ty, env)
            xc = x + '_eq' if pred == 'ne' else x
            ex = ('prim', 'not', [('var', xc)]) if pred == 'ne' else ('var', x)
            return ('letOp', ('m', ('cmp', o, RANGES[ty])), [B, A] if swap else [A, B], xc, nxt(dict(env, **{x: ex})))
        m = re.match(r'%([\w.]+) = (add|sub|mul|and|or|xor|shl|lshr|ashr|udiv|sdiv|urem|srem)((?: \w+)*?) (i\d+) (\S+), (\S+)$', s)
        if m:
            x, op, flags, ty, a, b = m.groups()
            fl = set(flags.split())
            if ty == 'i1' and op in ('and', 'or', 'xor') and not fl:   # row 511: bool logic as L1's and/or/not atoms
                A, B = val(operand(a, env)), val(operand(b, env))
                if boolnot and op == 'xor' and b == 'true':   # row 917: --bool-not here too, `xor i1 A, true` is L1's `not A`
                    d = ('prim', 'not', [A])
                else:
                    d = bool_xor(A, B) if op == 'xor' else ('prim', op, [A, B])
                return nxt(dict(env, **{x: d}))
            if ty not in RANGES:
                raise Reject('%s on %s' % (op, ty))
            n, A, B = RANGES[ty], lop(a, ty, env), lop(b, ty, env)
            rest = nxt(dict(env, **{x: ('var', x)}))
            if op in ('add', 'sub', 'mul') and fl <= {'nsw', 'nuw'}:
                if not fl:
                    return ('letOp', ('m', ('bin', op, n)), [A, B], x, rest)
                if fl == {'nsw', 'nuw'}:   # D5: both checks on the same operands; either condition faults
                    return ('letOp', ('m', ('chk', op + 'Nsw', n)), [A, B], x + '_nsw',
                            ('letOp', ('m', ('chk', op + 'Nuw', n)), [A, B], x, rest))
                return ('letOp', ('m', ('chk', op + fl.pop().capitalize(), n)), [A, B], x, rest)
            if fl:
                raise Reject('%s with %s (outside item 2: D5 names exact, and nsw/nuw on shl)' % (op, ' '.join(sorted(fl))))
            if op in ('and', 'or', 'xor'):
                return ('letOp', ('m', ('bin', op, n)), [A, B], x, rest)
            return ('letOp', ('m', ('chk', op, n)), [A, B], x, rest)
        m = re.match(r'%([\w.]+) = (sext|zext|trunc)((?: \w+)*?) (i\d+) (\S+) to (i\d+)$', s)
        if m:
            x, kind, flags, ty, a, ty2 = m.groups()
            if flags.strip():
                raise Reject('%s with %s (cast flags are outside item 2)' % (kind, flags.strip()))
            if kind == 'trunc' and ty2 == 'i1' and ty in RANGES:   # row 511: the low bit, as a bool: not (x & 1 == 0)
                n1, t1, z = RANGES[ty], x + '_t1', x + '_z'
                return ('letOp', ('m', ('bin', 'and', n1)), [lop(a, ty, env), ('bits', n1, 1)], t1,
                        ('letOp', ('m', ('cmp', 'eq', n1)), [('var', t1), ('bits', n1, 0)], z,
                         nxt(dict(env, **{x: ('prim', 'not', [('var', z)])}))))
            rest = nxt(dict(env, **{x: ('var', x)}))
            if ty == 'i1' and kind in ('zext', 'sext') and ty2 in RANGES:
                n2 = RANGES[ty2]
                one = ('bits', n2, 1 if kind == 'zext' else (1 << n2) - 1)
                return ('letE', ('ite', val(operand(a, env)), ('ret', one), ('ret', ('bits', n2, 0))), x, rest)
            if ty not in RANGES or ty2 not in RANGES:
                raise Reject('%s %s to %s (D7)' % (kind, ty, ty2))
            n1, n2 = RANGES[ty], RANGES[ty2]
            if (kind == 'trunc') != (n2 < n1) or n1 == n2:
                raise Reject('%s %s to %s' % (kind, ty, ty2))
            q = ('trunc', n2, n1) if kind == 'trunc' else (kind, n1, n2)
            return ('letOp', ('m', q), [lop(a, ty, env)], x, rest)
        m = re.match(r'ret (i\d+) (\S+)$', s)
        if m and m.group(1) in RANGES:
            out = ('ret', lop(m.group(2), m.group(1), env))
            for a_, _ in ([] if framecap else reversed(arrays)):   # row 593: a frame slot is popped, never freed
                out = ('letOp', 'free', [st['cap'][a_]], 'fr_' + a_, out)
            return out
        return None

    def go(ins, i, env, st, lab):
        if i == len(ins):
            raise Reject('block %s has no terminator' % lab)
        s, dbg = ins[i]
        loc = locs.get(dbg, (0, 0)) if dbg else (0, 0)
        table.append((lab, i, loc[0], loc[1], s))
        pm = re.match(r'%([\w.]+) = phi i(?:1|8|16|32|64) ', s)
        if pm and (lab, pm.group(1)) in phi_in:   # row 516: bound from the state at the block's entry; no code (row 836: iN too)
            return go(ins, i + 1, env, st, lab)
        if heap_names:   # row 786 (heapcap): the malloc emits nothing (the caller's region); `free` of it at offset 0 emits nothing
            hm = re.match(r'%([\w.]+) = call (?:noalias )?ptr @malloc\(', s)
            if hm and hm.group(1) in heap_names:
                return go(ins, i + 1, env, st, lab)
            fm = re.match(r'call void @free\(ptr (?:noundef )?%([\w.]+)\)(?: #\d+)?$', s)
            if fm:
                pv = operand('%' + fm.group(1), env)
                if pv[0] == 'ptr' and pv[1] in heap_names:
                    if pv[2] != ('int', 0):
                        raise Reject('free of an interior pointer of %s (C frees only what malloc returned): %s' % (pv[1], s))
                    return go(ins, i + 1, env, st, lab)
        sm9 = re.match(r'%([\w.]+) = select i1 (\S+), (i\d+) (\S+), (i\d+) (\S+)$', s)
        if sm9 and sm9.group(3) == sm9.group(5) and sm9.group(3) in RANGES:   # row 785 part 2 (A29): an integer select is
            x9, ty9 = sm9.group(1), sm9.group(3)                             # row 558's joined form, one copy of the rest

            def opd9(t):   # each mode's operand form: layer's `bits` constants (lop), the default's ints
                return lop(t, ty9, env) if layer else val(operand(t, env))
            return ('letE', ('ite', val(operand(sm9.group(2), env)), ('ret', opd9(sm9.group(4))), ('ret', opd9(sm9.group(6)))),
                    x9, go(ins, i + 1, dict(env, **{x9: ('var', x9)}), st, lab))
        if K:   # row 816 (intag): a pointer loaded from data, reads through a tagged pointer, a tagged slot, a tag's null test
            m = re.match(r'%([\w.]+) = load ptr, ptr %([\w.]+)$', s)
            if m and m.group(2) not in slots:   # a pointer loaded from DATA: an Int tag, at offset 0
                x, p = m.groups()
                pv = env.get(p, ('',))
                if pv[0] != 'ptr':
                    raise Reject('in-tag: a pointer loaded through a non-region pointer: %s' % s)
                elem_ok(pv[1], 'ptr', 'access width')
                if pv[1] not in tag_cells:
                    tag_cells.append(pv[1])
                return ('letOp', 'load', [st['cap'][pv[1]], pv[2]], x,
                        go(ins, i + 1, dict(env, **{x: ('tptr', ('var', x), ('int', 0))}), st, lab))
            m = re.match(r'%([\w.]+) = load (\S+), ptr %([\w.]+)$', s)
            if m and env.get(m.group(3), ('',))[0] == 'tptr':   # a read through a tagged pointer: the K-way dispatch
                x, ty, p = m.groups()
                if ty not in RANGES:
                    raise Reject('in-tag: a load of %s through a tagged pointer: %s' % (ty, s))
                tv = env[p]
                elem_ok(INTAG, ty, 'access width')
                raw = x + '_raw' if layer else x
                env2 = dict(env, **{x: ('var', x)})
                rest = (('letOp', ('m', ('ofInt', RANGES[ty])), [('var', raw)], x, go(ins, i + 1, env2, st, lab)) if layer
                        else go(ins, i + 1, env2, st, lab))
                if poison and ty == 'i8':
                    rest = pz_test(st['cap']['s1'], ('var', raw), raw, rest)
                return ('letE', tdisp(st, tv[1], tv[2], raw), raw, rest)
            m = re.match(r'store \S+ \S+, ptr %([\w.]+)$', s)
            if m and env.get(m.group(1), ('',))[0] == 'tptr':
                raise Reject('in-tag: a store through a tagged pointer (the caller\'s strings are read only): %s' % s)
            m = re.match(r'store ptr (\S+), ptr %([\w.]+)$', s)
            if m and m.group(2) in tagged:   # a tagged slot's store sets its tag and, if it moves, its offset
                v, p = m.groups()
                tv = operand(v, env)
                if tv[0] != 'tptr':
                    raise Reject('in-tag: the tagged slot %s holds a non-tagged pointer: %s' % (p, s))
                if p not in moving and tv[2] != ('int', 0):
                    raise Reject('in-tag: a tagged slot that does not move holds an offset: %s' % s)
                st2 = dict(st, tag=dict(st['tag'], **{p: tv[1]}))
                if p in moving:
                    st2 = dict(st2, off=dict(st['off'], **{p: tv[2]}))
                rest = go(ins, i + 1, env, st2, lab)
                if not (movechk and p in moving and cross_move(v[1:])):
                    return rest
                # row 536's probe of a moved pointer, through the dispatch: (s_t, o' - 1) when o' != 0
                o2, lab_ = tv[2], 'mc%d_%s' % (i, lab.replace('.', '_'))
                if p not in probed:
                    probed.append(p)
                pr = tdisp(st, tv[1], ('prim', 'sub', [o2, ('int', 1)]), lab_)
                if movechk_join:
                    return ('letE', ('ite', ('prim', 'eq', [o2, ('int', 0)]), ('ret', ('int', 0)),
                                     ('letE', pr, lab_, ('ret', ('int', 0)))), 'pj_' + lab_, rest)
                return ('ite', ('prim', 'eq', [o2, ('int', 0)]), rest, ('letE', pr, lab_, rest))
            m = re.match(r'%([\w.]+) = load ptr, ptr %([\w.]+)$', s)
            if m and m.group(2) in tagged:   # a tagged slot's load: (tag, offset)
                x, p = m.groups()
                t, o = st['tag'].get(p), (st['off'].get(p) if p in moving else ('int', 0))
                if t is None or o is None:
                    raise Reject('load of a ptr slot before its store: %s' % s)
                if p in moving:
                    slot_ptrs.add(x)
                return go(ins, i + 1, dict(env, **{x: ('tptr', t, o)}), st, lab)
            m = re.match(r'%([\w.]+) = icmp (eq|ne) ptr %([\w.]+), null$', s)
            if m and env.get(m.group(3), ('',))[0] == 'tptr':   # a REAL null test (tag = 0), not C2's assumption
                x, pred, p = m.groups()
                tv = env[p]
                if tv[2] != ('int', 0):
                    raise Reject('in-tag: a null compare of a tagged pointer at a nonzero offset: %s' % s)
                z = ('prim', 'eq', [tv[1], ('int', 0)])
                return go(ins, i + 1, dict(env, **{x: z if pred == 'eq' else ('prim', 'not', [z])}), st, lab)
        om = re.match(r'store ptr (\S+), ptr %([\w.]+)$', s) if outtag else None
        if om and om.group(2) not in slots:   # row 787 (outtag): a pointer written THROUGH a pointer parameter, as a tag
            pv = operand('%' + om.group(2), env)
            if pv[0] == 'ptr' and pv[1] in ptr_params:
                if om.group(1) == 'null':
                    tag = 0
                else:
                    vv = operand(om.group(1), env)
                    if not (vv[0] == 'ptr' and vv[1] in heap_names and vv[2] == ('int', 0)):
                        raise Reject('out-tag: only null or a heap-cap base is written through a pointer parameter: %s' % s)
                    tag = 1 + heap_names.index(vv[1])
                elem_ok(pv[1], 'ptr', 'access width')   # the parameter's cells hold tags; any other width on it is refused
                if pv[1] not in outtag_regions:
                    outtag_regions.append(pv[1])
                return ('letOp', 'store', [st['cap'][pv[1]], pv[2], ('int', tag)], 'st%d_%s' % (i, lab.replace('.', '_')),
                        go(ins, i + 1, env, st, lab))
        cm = re.match(r'%([\w.]+) = icmp (eq|ne) ptr %([\w.]+), null$', s)
        if cm:   # row 531 C2: a region pointer is never null in T's model. T's ASSUMPTION; the triple's precondition carries it
            if operand('%' + cm.group(3), env)[0] != 'ptr':
                raise Reject('icmp with null on a non-pointer: %s' % s)
            assumed_nonnull.append('%%%s at %s:%d' % (cm.group(3), lab, loc[0]))
            return fprobe(cm.group(3), operand('%' + cm.group(3), env), i, lab, st,   # row 737: a formed pointer's null compare
                          go(ins, i + 1, dict(env, **{cm.group(1): ('bool', cm.group(2) == 'ne')}), st, lab))
        em = re.match(r'%([\w.]+) = icmp (eq|ne) ptr %([\w.]+), %([\w.]+)$', s) if ptreq else None
        if em:   # row 836 B2 (PREDICTIONS-T-DNRULES): two pointers in ONE region are equal iff their offsets are (C defines it there)
            x, pred, a_, b_ = em.groups()
            pa, pb = operand('%' + a_, env), operand('%' + b_, env)
            if pa[0] != 'ptr' or pb[0] != 'ptr':   # a nullable, tagged or integer-cast pointer: refused as before
                raise Reject('a pointer used as a value: %s' % s)
            if pa[1] != pb[1]:
                raise Reject('pointer equality across two regions (T reads each region as its own object): %s' % s)
            z = ('prim', 'eq', [pa[2], pb[2]])
            rest = go(ins, i + 1, dict(env, **{x: z if pred == 'eq' else ('prim', 'not', [z])}), st, lab)
            return fprobe(a_, pa, i, lab, st, fprobe(b_, pb, i, lab, st, rest))   # row 737: a formed pointer escaping by the compare
        pm = re.match(r'%([\w.]+) = ptrtoint ptr %([\w.]+) to i64$', s)
        if pm:   # row 535 C5 (PREDICTIONS-T-STRLCPY): a pointer's (region, offset), for a difference within one region; no code
            pv = operand('%' + pm.group(2), env)
            if pv[0] != 'ptr':
                raise Reject('ptrtoint of a non-pointer: %s' % s)
            return fprobe(pm.group(2), pv, i, lab, st,   # row 737: a formed pointer escaping into arithmetic is probed
                          go(ins, i + 1, dict(env, **{pm.group(1): ('ptrint', pv[1], pv[2])}), st, lab))
        dm = re.match(r'%([\w.]+) = sub i64 %([\w.]+), %([\w.]+)$', s)
        if dm and 'ptrint' in (env.get(dm.group(2), ('',))[0], env.get(dm.group(3), ('',))[0]):
            a_, b_ = env.get(dm.group(2), ('',)), env.get(dm.group(3), ('',))
            if a_[0] != 'ptrint' or b_[0] != 'ptrint':
                raise Reject('a pointer used as a value: %s' % s)
            if a_[1] != b_[1]:
                raise Reject('pointer difference across two regions (C defines p - q only within one object): %s' % s)
            if region_ty.get(a_[1]) is None:   # row 542 G6a: not typed YET in program order; tested at the end (TS6's M-G6a undoes it)
                deferred_i8.append((a_[1], s))
            elif region_ty.get(a_[1]) != 'i8':
                raise Reject('pointer difference on a region of %s (only i8 cells, where a byte is an element): %s' % (region_ty.get(a_[1]), s))
            d = ('prim', 'sub', [a_[2], b_[2]])
            if layer:
                return ('letOp', ('m', ('ofInt', 64)), [d], dm.group(1), go(ins, i + 1, dict(env, **{dm.group(1): ('var', dm.group(1))}), st, lab))
            return go(ins, i + 1, dict(env, **{dm.group(1): d}), st, lab)
        if layer:
            r = go_layer(s, ins, i, env, st, lab)
            if r is not None:
                return r
        m = re.match(r'%([\w.]+) = alloca (\[(\d+) x (i\d+)\]|\S+)$', s)
        if m:
            if m.group(3) and framecap:   # row 593: no alloc; the cap is the state slot's projection, seeded with ARG_<array>
                body = go(ins, i + 1, env, st, lab)
                if poison and m.group(4) == 'i8':
                    for j in reversed(range(int(m.group(3)))):
                        body = ('letOp', 'store', [st['cap'][m.group(1)], ('int', j), ('int', -1)], 'pz%d_%s' % (j, m.group(1)), body)
                return body
            if m.group(3):
                nm = 'cap_' + m.group(1)
                st2 = dict(st, cap=dict(st['cap'], **{m.group(1): ('var', nm)}))
                body = go(ins, i + 1, env, st2, lab)
                if poison and m.group(4) == 'i8':
                    for j in reversed(range(int(m.group(3)))):
                        body = ('letOp', 'store', [('var', nm), ('int', j), ('int', -1)], 'pz%d_%s' % (j, m.group(1)), body)
                return ('letOp', 'alloc', [('int', int(m.group(3)))], nm, body)
            return go(ins, i + 1, env, st, lab)   # a promoted scalar slot: no code
        m = re.match(r'store (\S+) (\S+), ptr %([\w.]+)$', s)
        if m:
            ty, v, p = m.groups()
            if p in slots:
                if ty == 'ptr':
                    if p in nullable:   # row 542 G8: the flag is true after `store ptr null`, false after any other store
                        st = dict(st, nul=dict(st['nul'], **{p: ('bool', v == 'null')}))
                        if v == 'null':
                            return go(ins, i + 1, env, st, lab)
                    pv = operand(v, env)
                    if p in moving:   # row 531 C1: the store sets the slot's offset; its region must be the slot's one region
                        if pv[0] != 'ptr':
                            raise Reject('a ptr slot must hold a pointer: %s' % s)
                        if pslot_region.setdefault(p, pv[1]) != pv[1]:
                            raise Reject('ptr slot %s holds two regions' % p)
                        rest = go(ins, i + 1, env, dict(st, off=dict(st['off'], **{p: pv[2]})), lab)
                        if not movechk or not cross_move(v[1:]):   # a base store sets 0 and a copy keeps an offset: no probe (MC5);
                            # row 708: a self OR cross move (a gep of a slot's pointer) makes a new offset, so it is probed
                            return rest
                        # row 536 (PREDICTIONS-T-MOVECHK): the stored offset o' must lie in [0, R] (C's one-past-the-end rule). A probe
                        # load at o' - 1 when o' != 0 faults exactly outside it; its value is never read, and the rest runs in both arms.
                        o2 = pv[2]
                        if p not in probed:   # row 538: info and the header name only the slots actually probed
                            probed.append(p)
                        if movechk_join:   # row 558: the probe as a statement before ONE copy of the rest (no copy per probe)
                            lab_ = 'mc%d_%s' % (i, lab.replace('.', '_'))
                            return ('letE', ('ite', ('prim', 'eq', [o2, ('int', 0)]), ('ret', ('int', 0)),
                                             ('letOp', 'load', [st['cap'][pv[1]], ('prim', 'sub', [o2, ('int', 1)])], lab_,
                                              ('ret', ('int', 0)))), 'pj_' + lab_, rest)
                        return ('ite', ('prim', 'eq', [o2, ('int', 0)]), rest,
                                ('letOp', 'load', [st['cap'][pv[1]], ('prim', 'sub', [o2, ('int', 1)])],
                                 'mc%d_%s' % (i, lab.replace('.', '_')), rest))
                    if pv[0] != 'ptr' or pv[2] != ('int', 0):
                        raise Reject('a ptr slot must hold a region base: %s' % s)
                    if pslot_region.setdefault(p, pv[1]) != pv[1]:
                        raise Reject('ptr slot %s holds two regions' % p)
                    return go(ins, i + 1, env, st, lab)
                st2 = dict(st, slot=dict(st['slot'], **{p: val(operand(v, env))}))
                return go(ins, i + 1, env, st2, lab)
            pv = operand('%' + p, env)
            if pv[0] != 'ptr':
                raise Reject('store through a non-pointer')
            if pv[1] in readonly:   # row 557 TG5
                raise Reject('a store into the read-only global @%s' % pv[1])
            elem_ok(pv[1], ty, 'access width')
            if ty == 'i8' and re.fullmatch(r'-?\d+', v) and not (0 <= int(v) <= 255):
                raise Reject('an i8 constant outside 0..255 (%s): cells hold the unsigned value' % v)
            nm = 'st%d_%s' % (i, lab.replace('.', '_'))
            return ('letOp', 'store', [st['cap'][pv[1]], pv[2], val(operand(v, env))], nm, go(ins, i + 1, env, st, lab))
        m = re.match(r'%([\w.]+) = load (\S+), ptr %([\w.]+)$', s)
        if m:
            x, ty, p = m.groups()
            if p in slots:
                if ty == 'ptr':
                    if p not in pslot_region:
                        raise Reject('load of a ptr slot before its store: %s' % s)
                    if p in nullable:   # row 542 G8: (region, offset, flag); accepted only by `ret`
                        o = st['off'].get(p) if p in moving else ('int', 0)
                        if o is None or st['nul'].get(p) is None:
                            raise Reject('load of a ptr slot before its store: %s' % s)
                        return go(ins, i + 1, dict(env, **{x: ('nptr', pslot_region[p], o, st['nul'][p])}), st, lab)
                    if p in moving:   # row 531 C1: (region, the slot's current offset)
                        o = st['off'].get(p)
                        if o is None:
                            raise Reject('load of a ptr slot before its store: %s' % s)
                        slot_ptrs.add(x)
                        return go(ins, i + 1, dict(env, **{x: ('ptr', pslot_region[p], o)}), st, lab)
                    env2 = dict(env, **{x: ('ptr', pslot_region[p], ('int', 0))})
                    return go(ins, i + 1, env2, st, lab)
                v = st['slot'].get(p)
                if v is None:
                    raise Reject('load of slot %s before any store in this block and no incoming value' % p)
                return go(ins, i + 1, dict(env, **{x: v}), st, lab)
            pv = operand('%' + p, env)
            if pv[0] != 'ptr':
                raise Reject('load through a non-pointer')
            elem_ok(pv[1], ty, 'access width')
            rest = go(ins, i + 1, dict(env, **{x: ('var', x)}), st, lab)
            if poison and ty == 'i8':
                rest = pz_test(st['cap'][pv[1]], ('var', x), x, rest)
            return ('letOp', 'load', [st['cap'][pv[1]], pv[2]], x, rest)
        m = re.match(r'%([\w.]+) = icmp (\w+) (\S+) (\S+), (\S+)$', s)
        if m:
            x, pred, ty, a, b = m.groups()
            if pred not in ICMP:
                raise Reject('icmp %s (unsigned compares are outside the first subset)' % pred)
            return go(ins, i + 1, dict(env, **{x: ICMP[pred](val(operand(a, env)), val(operand(b, env)))}), st, lab)
        m = re.match(BOOLNOT_RE, s) if boolnot else None
        if m:   # row 910 boolnot: a C `!` whose value is used, outside layer mode (in layer mode go_layer reads it first: row 917)
            return go(ins, i + 1, dict(env, **{m.group(1): ('prim', 'not', [val(operand(m.group(2), env))])}), st, lab)
        m = re.match(r'%([\w.]+) = (add|sub|mul)((?: nuw| nsw)*) (\S+) (\S+), (\S+)$', s)
        if m:
            x, op, flags, ty, a, b = m.groups()
            if not flags.strip():
                raise Reject('%s without nsw/nuw (wrapping needs a mod L1 lacks): %s' % (op, s))
            w = RANGES.get(ty)
            if w is None:
                raise Reject('arith on %s' % ty)
            lo, hi = (-(2 ** (w - 1)), 2 ** (w - 1) - 1) if 'nsw' in flags else (0, 2 ** w - 1)
            if 'nsw' in flags and 'nuw' in flags:
                lo, hi = 0, 2 ** (w - 1) - 1
            r = ('var', x)
            chk = ('prim', 'and', [('prim', 'le', [('int', lo), r]), ('prim', 'le', [r, ('int', hi)])])
            rest = go(ins, i + 1, dict(env, **{x: r}), st, lab)
            return ('letE', ('ret', ('prim', op, [val(operand(a, env)), val(operand(b, env))])), x, ('ite', chk, rest, FAULT))
        m = re.match(r'%([\w.]+) = (sext|zext)(?: nneg)? (\S+) (\S+) to (\S+)$', s)
        if m:
            x, kind, ty, a, ty2 = m.groups()
            if kind == 'sext' and ty == 'i8':
                # row 504: T holds an i8 value as its cell value 0..255 (the unsigned reading), so sext is exact as v - 256 when
                # v >= 128 (selftest A13, against the native binary). It was REJECTED. The refuter probe that asked for the rejection
                # (A6, R1 A1 / R4 H4) feared a clean-running WRONG term; A13 checks the term against native, and the identity fails A13.
                xs = x + '_sx'
                fix = ('letE', ('ret', val(operand(a, env))), xs,
                       ('ite', ('prim', 'lt', [('var', xs), ('int', 128)]),
                        ('ret', ('var', xs)), ('ret', ('prim', 'sub', [('var', xs), ('int', 256)]))))
                return ('letE', fix, x, go(ins, i + 1, dict(env, **{x: ('var', x)}), st, lab))
            if kind == 'zext' and ty == 'i1':
                # row 498: an i1 is a bool in T (icmp yields one); C's value of a comparison is 0 or 1, so zext is `if v then 1 else 0`
                # (selftest A11). The identity passed the bool on, and an int operator on it stuck.
                fix = ('ite', val(operand(a, env)), ('ret', ('int', 1)), ('ret', ('int', 0)))
                return ('letE', fix, x, go(ins, i + 1, dict(env, **{x: ('var', x)}), st, lab))
            if kind == 'zext' and ty in ('i16', 'i32', 'i64'):
                # row 493 (council 11-29 Q-2 (f)): T holds an iN value (N >= 16) as its SIGNED reading, so zext is exact only as
                # v + 2^N when v < 0. The identity kept -1 where the machine has 2^N - 1 (selftest A10). i8 is unchanged: its
                # values are cell values 0..255, already unsigned, and the green term's zext i8 stays byte-identical.
                xs = x + '_zx'
                fix = ('letE', ('ret', val(operand(a, env))), xs,
                       ('ite', ('prim', 'lt', [('var', xs), ('int', 0)]),
                        ('ret', ('prim', 'add', [('var', xs), ('int', 2 ** RANGES[ty])])), ('ret', ('var', xs))))
                return ('letE', fix, x, go(ins, i + 1, dict(env, **{x: ('var', x)}), st, lab))
            return go(ins, i + 1, dict(env, **{x: val(operand(a, env))}), st, lab)
        # row 531 C3: `inbounds nuw` is read as `inbounds` (T's offset is exact; the safety triple bounds it)
        m = re.match(r'%([\w.]+) = getelementptr inbounds (?:nuw )?(\S+|\[\d+ x i\d+\]), ptr %([\w.]+), (.+)$', s)
        if m:
            x, ety, p, idxs = m.groups()
            formed.add(x)   # row 737: x is a pointer formed in registers
            pv = operand('%' + p, env)
            if pv[0] != 'ptr' and not (K and pv[0] == 'tptr'):
                raise Reject('gep on a non-pointer')
            reg = pv[1] if pv[0] == 'ptr' else INTAG   # row 816: a tagged pointer's element type is the strings' (INTAG's)
            chain = pv[2] != ('int', 0) and p not in slot_ptrs   # row 531 C1: one index from a moving slot's (region, offset)
            if chain and pv[0] == 'tptr':
                raise Reject('in-tag: a GEP of a GEP on a tagged pointer: %s' % s)
            if chain:
                if not gepchain:
                    raise Reject('a GEP of a GEP (pointer arithmetic is one index from a region base in the first subset): %s' % s)
                chained.append(x)   # row 788: offsets compose; the intermediate pv is probed before the rest

            def wrap(t):
                return gc_wrap(pv, i, lab, st, t) if chain else t
            ix = [t.strip().split() for t in idxs.split(',')]
            if ety.startswith('['):
                if len(ix) != 2 or ix[0][1] != '0':
                    raise Reject('array gep must be [.., 0, k]: %s' % s)
                k = ix[1][1]
                elem_ok(reg, re.fullmatch(r'\[\d+ x (i\d+)\]', ety).group(1), 'GEP scale')
            else:
                if len(ix) != 1 or (ety not in RANGES and not (K and ety == 'ptr')):   # row 816: a `ptr` element is one cell
                    raise Reject('gep form: %s' % s)
                k = ix[0][1]
                elem_ok(reg, ety, 'GEP scale')
            ko = val(operand(k, env))
            if layer and ko[0] != 'int':   # D4: a `bits N` index is read signed, so a negative index is still an INDEX fault
                kt = (ix[1] if ety.startswith('[') else ix[0])[0]
                if kt not in RANGES:
                    raise Reject('gep index of %s' % kt)
                ixn = x + '_ix'
                off = ('prim', 'add', [pv[2], ('var', ixn)])
                return wrap(('letOp', ('m', ('toIntS', RANGES[kt])), [ko], ixn,
                             go(ins, i + 1, dict(env, **{x: (pv[0], pv[1], off)}), st, lab)))
            off = ('prim', 'add', [pv[2], ko])
            return wrap(go(ins, i + 1, dict(env, **{x: (pv[0], pv[1], off)}), st, lab))
        m = re.match(r'br i1 (\S+), label %([\w.]+), label %([\w.]+)$', s)
        if m:
            c, a, b = m.groups()
            return ('ite', val(operand(c, env)), jump(a, st, lab, env), jump(b, st, lab, env))
        m = re.match(r'br label %([\w.]+)$', s)
        if m:
            return jump(m.group(1), st, lab, env)
        m = re.match(r'ret (\S+) (\S+)$', s)
        if m:
            pv = operand(m.group(2), env)
            # row 542 G7: pair (bool true) offset, for a PARAMETER's region only: a local array is freed before the ret, so a pointer
            # into it dangles and stays refused (selftest A8's ret_local, which the first cut accepted). TS6's M-G7 undoes this line.
            # row 817 (retheap, PREDICTIONS-T-RETHEAP): also a HEAP-CAP region's, when the function never frees (heapcap emits
            # nothing for `free`, so a pointer returned after a free would dangle unseen).
            if m.group(1) == 'ptr' and pv[0] in ('ptr', 'nptr') and (pv[1] in ptr_params or (retheap and pv[1] in heap_names)):
                if pv[1] in heap_names and frees:
                    raise Reject('ret-heap: a returned pointer into %s, and the function frees (heapcap drops free, so it could '
                                 'dangle unseen): %s' % (pv[1], frees[0]))
                if ret_region.setdefault('r', pv[1]) != pv[1]:
                    raise Reject('returned pointers of two regions: %s' % s)
                out = ('ret', ('pair', ('bool', True), pv[2]))
                if pv[0] == 'nptr':   # row 542 G8: NULL returns pair (bool false) (int 0)
                    out = ('ite', pv[3], ('ret', ('pair', ('bool', False), ('int', 0))), out)
                out = fprobe(m.group(2)[1:], pv, i, lab, st, out)   # row 737: a formed pointer returned is probed
            else:
                out = ('ret', val(pv))
            for a, _ in ([] if framecap else reversed(arrays)):   # row 593: a frame slot is popped, never freed
                out = ('letOp', 'free', [st['cap'][a]], 'fr_' + a, out)
            return out
        raise Reject('outside the first subset: %s' % s)

    # row 837 B4 (PREDICTIONS-T-LIVELOAD, liveload): a LOAD from a promoted slot read in a LATER block Y is bound at Y's entry to
    # the slot's value in Y's entry state, when no store to the slot can come between: none after the load in its block X, and
    # none in a block on a path from X's successors to Y that does not pass through X again (passing X re-runs the load); Y
    # itself counts only if such a path returns to Y. Otherwise refused when Y is built (program order). Off: nothing computed.
    livein = {}
    if liveload:
        defs_ = {}
        for lab, ins in blocks:
            for k_, (s_, _) in enumerate(ins):
                lm_ = re.match(r'%([\w.]+) = load (\S+), ptr %([\w.]+)$', s_)
                if lm_ and lm_.group(3) in slots:
                    defs_[lm_.group(1)] = (lab, k_, lm_.group(3))
        for lab, ins in blocks:
            own_ = {m_.group(1) for s_, _ in ins for m_ in [re.match(r'%([\w.]+) = ', s_)] if m_}
            for s_, _ in ins:
                if re.match(r'%[\w.]+ = phi ', s_):
                    continue   # a phi's incoming operand is read at the edge, in its predecessor
                for x_ in re.findall(r'%([\w.]+)', s_.split(' = ', 1)[-1] if re.match(r'%[\w.]+ = ', s_) else s_):
                    if x_ in own_ or x_ not in defs_ or defs_[x_][0] == lab or any(b_[0] == x_ for b_ in livein.get(lab, [])):
                        continue
                    X_, k_, slot_ = defs_[x_]
                    stores_ = lambda b: [t_ for t_, _ in dict(blocks)[b] if re.match(r'store \S+ \S+, ptr %' + re.escape(slot_) + r'$', t_)]

                    def reach(starts, step, avoid):
                        seen_, todo_ = set(), list(starts)
                        while todo_:
                            y_ = todo_.pop()
                            if y_ in seen_ or y_ == avoid:
                                continue
                            seen_.add(y_)
                            todo_.extend(step(y_))
                        return seen_
                    fwd_ = reach(succ[X_], lambda b: succ[b], X_)          # from X's successors, never re-entering X
                    back_ = reach(preds[lab], lambda b: preds[b], X_)      # the blocks that reach Y, never through X
                    between_ = (fwd_ & back_) - {lab}
                    if lab in reach(succ[lab], lambda b: succ[b], X_):     # Y on a cycle that avoids X: its own stores count
                        between_.add(lab)
                    hit_ = [t_ for t_, _ in dict(blocks)[X_][k_ + 1:] if re.match(r'store \S+ \S+, ptr %' + re.escape(slot_) + r'$', t_)]
                    hit_ += [t_ for b_ in sorted(between_) for t_ in stores_(b_)]
                    if slot_ty[slot_] == 'ptr' and (slot_ in nullable or slot_ in tagged):
                        hit_ = ['(slot %%%s is nullable or tagged)' % slot_]
                    bad_ = ('live-load: %%%s (a load of %%%s in %s) is read in %s, and a store to %%%s may come between: %s'
                            % (x_, slot_, X_, lab, slot_, hit_[0])) if hit_ else None
                    livein.setdefault(lab, []).append((x_, slot_, bad_))
    liveload_info = []
    # the dispatcher: blocks chained by tag, the last else is the fault
    bodies = [(lab, block(lab, ins)) for lab, ins in blocks]   # program order: the first rejection is the first in the file
    for r_, s_ in deferred_i8:   # row 542 G6a: the region's ONE element type, now that every block is built
        if region_ty.get(r_) != 'i8':
            raise Reject('pointer difference on a region of %s (only i8 cells, where a byte is an element): %s' % (region_ty.get(r_), s_))
    disp = bodies[-1][1] if nodefault else FAULT
    for lab, b in reversed(bodies[:-1] if nodefault else bodies):
        disp = ('ite', ('prim', 'eq', [('fst', ('var', 'x')), ('int', tag[lab])]), b, disp)
    D = ('code', True, ['x', 'self'], disp)
    init, entry = [], []
    ptype = {n: t for t, n in params}
    for kind, n in layout:
        if kind == 'param':
            if layer:   # D2: the parameter enters as `ofInt N`, bound before the dispatcher so the state is `bits N` from the start
                entry.append(('pv_' + n, RANGES[ptype[n]], 'ARG_' + n))
                init.append(('var', 'pv_' + n))
            else:
                init.append(('var', 'ARG_' + n))
        elif kind == 'slot':
            init.append(zero_of(n))
        elif kind == 'phi' and phi_ty.get(n) != 'i1':   # row 836 B3: an iN phi's slot, `bits N` 0 in layer mode (D1's one type)
            init.append(('bits', RANGES[phi_ty[n]], 0) if layer else ('int', 0))
        elif kind == 'phi':
            init.append(('bool', False))   # row 516: never read before its edge writes it (a phi is defined on every edge in)
        elif kind == 'poff':   # row 836 B1: the shared pointer's offset into BASE, an Int argument (the caller's contract bounds it)
            init.append(('var', 'ARG_' + n))
        elif kind == 'nul':
            init.append(('bool', False))   # row 542 G8: never read before a store sets it (the load is refused until then)
        elif kind == 'tag':
            init.append(('int', 0))   # row 816: a tagged slot's tag, never read before its base store (the load is refused)
        elif n in ptr_params:
            init.append(('cap', 'ARG_' + n))
        elif kind == 'cap' and n in heap_names:   # row 786: the malloc's region, provided by the caller (heapcap)
            init.append(('cap', 'ARG_' + n))
        elif kind == 'cap' and n in tag_regions:   # row 816: the caller's string region s_j (intag)
            init.append(('cap', 'ARG_' + n))
        elif framecap and kind == 'cap':   # row 593: the array's frame region, provided by the caller. Kind 'cap' only: the
            init.append(('cap', 'ARG_' + n))   # else below also takes a moving slot's 'off' (its 0), which framecap must not touch
        else:
            init.append(('int', 0))   # an array's cap before its alloc: never read before the entry block binds it
    prog = ('app', D, ('pair', ('int', 0), tup(init)))
    for pv, w, arg in reversed(entry):
        prog = ('letOp', ('m', ('ofInt', w)), [('var', arg)], pv, prog)
    info = {'fname': fname, 'params': params, 'layout': layout, 'slots': slots, 'arrays': arrays,
            'ptr_slots': pslot_region, 'undef_passed': sorted(promoted_undef), 'labels': labels, 'layer': layer}
    if assumed_nonnull:   # only when T folded one, so an output without a null compare is byte-identical to row 531's
        info['assumed_nonnull'] = assumed_nonnull
    if movechk and probed:   # row 536: named only when a probe was emitted, so every other output is unchanged (row 538: probed only)
        info['movechk'] = probed
        if movechk_join:   # row 558
            info['movechk_join'] = True
    if poison_join:   # row 730: named only when the flag is set, so every other output is unchanged
        info['poison_join'] = True
    if fprobed:   # row 737: named only when a formed-pointer probe was emitted, so every other output is unchanged
        info['movechk_formed'] = fprobed
    if nullable:   # row 542 G8 and G7: named only when present, so every other output is unchanged
        info['nullable'] = nullable
    if ret_region:
        info['ret_region'] = ret_region['r']
    if globals_init:   # row 557: named only when present, so every other output is unchanged
        info['globals'] = globals_init
    if framecap and arrays:   # row 593: named only when present, so every other output is unchanged
        info['framecap'] = [a for a, _ in arrays]
    if heaps:   # row 786: [name, malloc's size token]; named only when present, so every other output is unchanged
        info['heapcap'] = heaps
    if outtag_regions:   # row 787: named only when present
        info['outtag'] = outtag_regions
    if chained:   # row 788: named only when present
        info['gepchain'] = chained
    if K:   # row 816: named only when the flag is set
        info['intag'] = {'k': K, 'slots': tagged, 'cells': tag_cells}
    if shared:   # row 836 B1: named only when the flag is set
        info['oneregion'] = {'base': obase, 'shared': shared}
    if liveload_info:   # row 837 B4: named only when a binding was made
        info['liveload'] = liveload_info
    if n_voidret:   # row 910: named only when the rule read a line (VN2's first run: named whenever the flag was set, so every
        info['voidret'] = n_voidret   # accepted file's info moved; prog, table and Lean text did not)
    if n_boolnot:   # row 910: likewise; in layer mode too since row 917
        info['boolnot'] = n_boolnot
    return prog, info, table


def lean_file(prog, info, name):
    # parameters are spliced as Lean variables: replace the named ARG_ vars before de Bruijn printing
    def splice(o):
        if isinstance(o, tuple):
            if o[0] == 'var' and isinstance(o[1], str) and o[1].startswith('ARG_'):
                return ('lean', o[1])
            if o[0] == 'cap' and isinstance(o[1], str):
                return ('cap', o[1])
            return tuple(splice(x) for x in o)
        if isinstance(o, list):
            return [splice(x) for x in o]
        return o
    sp = splice(prog)                      # ('app', ('code', True, ['x','self'], disp), init), in layer mode under D2's ofInt chain
    cv = info.get('capvar')                # row 564: Γ₀ = the caps, the FIRST-seen cap outermost (the highest index)
    g0 = ['CAP_' + c[4:] for c in reversed(cv)] if cv else []
    pre, sc = [], list(g0)
    while sp[0] == 'letOp':
        pre.append('(.letOp (.m %s) [%s] ' % (q_lean(sp[1][1]), ', '.join(lean_opd(a, sc) for a in sp[2])))
        sc = [sp[3]] + sc
        sp = sp[4]
    assert sp[0] == 'app' and sp[1][0] == 'code' and sp[1][1] is True
    body = lean_code(sp[1][3], list(sp[1][2]))
    init = lean_opd(sp[2], sc)
    args = ' '.join('(%s : Int)' % ('ARG_' + n) for t, n in info['params'] if not (cv and ('ARG_' + n) in cv))
    fr = info.get('framecap')   # row 593: a frame array is a trailing argument unless capvar made it a Γ₀ variable
    if fr:
        args = ' '.join(([args] if args else []) + ['(%s : Int)' % ('ARG_' + a) for a in fr if not (cv and ('ARG_' + a) in cv)])
    hp = [h for h, _ in info.get('heapcap', [])]   # row 786: a heap region is a trailing argument too, as a frame array is
    if hp:
        args = ' '.join(([args] if args else []) + ['(%s : Int)' % ('ARG_' + a) for a in hp if not (cv and ('ARG_' + a) in cv)])
    it = info.get('intag')   # row 816: the caller's string regions s1..sK, trailing arguments unless capvar made them Γ₀
    if it:
        args = ' '.join(([args] if args else []) + ['(ARG_s%d : Int)' % j for j in range(1, it['k'] + 1)
                                                      if not (cv and ('ARG_s%d' % j) in cv)])
    nn = info.get('assumed_nonnull')   # row 531 Add. 1 (evidence READ-531 Q2): a folded null compare is named where the term is read
    nnl = ('/- ASSUMED NON-NULL by T (C2): ' + ', '.join(nn) + '. A proof about this term must take each as a precondition. -/\n'
           if nn else '')
    if info.get('movechk'):   # row 536
        nnl += ('/- MOVECHK (row 536): every store into a moving slot (%s) probes (cap, o\' - 1) when its new offset o\' != 0. -/\n'
                % ', '.join(info['movechk']))
        if info.get('movechk_join'):   # row 558
            nnl += '/- MOVECHK-JOIN (row 558): each probe is a statement (letE) before ONE copy of the rest, never a copy per arm. -/\n'
    if info.get('movechk_formed'):   # row 737
        nnl += ('/- MOVECHK-FORMED (row 737): every pointer formed in registers (%s) probes (cap, o - 1) where it escapes (ptrtoint, '
                'ret, null compare) when its offset o != 0. -/\n' % ', '.join(info['movechk_formed']))
    if info.get('ret_region'):   # row 542
        nnl += ('/- RETURNS A POINTER (row 542): `pair (bool true) o` for offset o into region %s%s. -/\n'
                % (info['ret_region'], '; NULL is `pair (bool false) 0` (nullable: %s)' % ', '.join(info['nullable'])
                   if info.get('nullable') else ''))
        if info['ret_region'] in [h for h, _ in info.get('heapcap', [])]:   # row 817: only reachable under --ret-heap
            nnl += ('/- RET-HEAP (row 817): %s is a HEAP-CAP region (the caller provides it, heapcap\'s trust); the function never '
                    'frees (T refuses --ret-heap otherwise), so the returned pointer does not dangle. -/\n' % info['ret_region'])
    if cv:   # row 564: absent unless --cap-var, so every other output is unchanged
        nnl += ('/- CAP-VAR (row 564): the caps are Γ₀ VARIABLES, not parameters: Γ₀ = [%s] (index 0 first), each `tcap`, owned. Every '
                'memory op\'s cap operand is a variable (a letE binds it first). -/\n' % ', '.join(g0))
    if fr:   # row 593: absent unless --frame-cap found an array, so every other output is unchanged
        nnl += ('/- FRAME-CAP (row 593): the entry-block array(s) %s are slots of the callee\'s frame, so each is a CALLER-PROVIDED '
                'region (%s): no alloc and no free. A proof about this term takes each region\'s length as the array\'s, and '
                'assumes nothing of its contents. -/\n' % (', '.join(fr), 'a Γ₀ cap' if cv else 'a trailing argument'))
    if it:   # row 816: absent unless --in-tag, so every other output is unchanged
        nnl += ('/- IN-TAG (row 816): the cells of %s hold Int TAGS, not addresses: 0 is NULL, and j in 1..%d names the caller\'s '
                'string region s_j (%s). A load through a tagged pointer dispatches %d ways; tag 0 or a tag past %d faults (a load '
                'at -1). Tagged slots: %s. DECLARED DEVIATION: the caller\'s pointer array holds tags, at x86 too, so the program '
                'verified is not byte-for-byte the C caller\'s. -/\n'
                % (', '.join(it['cells']) or '(no region)', it['k'],
                   ', '.join(('CAP_s%d' if cv else 'ARG_s%d') % j for j in range(1, it['k'] + 1)), it['k'], it['k'],
                   ', '.join(it['slots']) or 'none'))
    orr = info.get('oneregion')
    if orr:   # row 836: absent unless --one-region, so every other output is unchanged
        nnl += ('/- ONE-REGION (row 836): the pointer parameters %s point INTO %s\'s region: none is a region of its own, and each '
                'enters as (%s\'s cap, its Int OFFSET argument: %s). CALLER\'S CONTRACT, ASSUMED and not checked by T: 0 <= each '
                'offset <= the length of %s (C\'s one-past-the-end rule); any order between them the function needs is the '
                'triple\'s precondition. -/\n'
                % (', '.join(orr['shared']), orr['base'], orr['base'], ', '.join('ARG_' + p_ for p_ in orr['shared']), orr['base']))
    gtext = ''
    for g, gty, vals in info.get('globals', []):   # row 557: absent unless a global was entered, so every other output is unchanged
        where_ = ('the Γ₀ variable CAP_%s' % g) if (cv and ('ARG_' + g) in cv) else ('the trailing argument ARG_%s' % g)   # row 564
        nnl += ('/- READ-ONLY GLOBAL (row 557): @%s is %s, ASSUMED INITIALISED (C3): its %d cells hold '
                '`%s_%s_init` (%s cells as T writes them, toInt_u %s). A proof about this term must take that as a precondition; '
                'T refuses any store into it. -/\n' % (g, where_, len(vals), name, g, gty, gty[1:]))
        gtext += 'def %s_%s_init : List Int := [%s]\n\n' % (name, g, ', '.join(str(v) for v in vals))
    return ('/- GENERATED by brownfield/tools/llvm2s1.py (T, mechanical, UNTRUSTED). Do not edit; regenerate.\n'
            '  `%s_body` is the dispatcher (scope: index 0 = pair(tag, state), index 1 = itself). -/\n'
            '%s'
            'import VIRC.Lower\n\nnamespace Brownfield\nopen VIRC VIRL1 VIRL2\n\n'
            '%s'
            'def %s_body : Code :=\n  %s\n\n'
            'def %s %s : Code :=\n  %s(.app (.code true %s_body) %s)%s\n\nend Brownfield\n'
            % (name, nnl, gtext, name, body, name, args, ''.join(pre), name, init, ')' * len(pre)))


# ---------------------------------------------------------------- a reference S1 interpreter (mirrors compiler/VIRC/IRSem.lean)
def interp(prog, args, store, fuel=100000):
    """Runs the named AST with ARG_ values. store: {'H':{addr:int}, 'R':{base:len}}. Returns ('done',v)|('stuck',why,steps)|('fuel',)."""
    def ev(o, rho):
        t = o[0]
        if t == 'var':
            n = o[1]
            if isinstance(n, str) and n.startswith('ARG_'):
                return ('int', args[n[4:]]) if not isinstance(args[n[4:]], tuple) else args[n[4:]]
            for nm, v in rho:
                if nm == n:
                    return v
            if isinstance(n, str) and n.startswith('CAP_') and n[4:] in args:   # row 564: a Γ₀ cap (capvar), after every local
                return args[n[4:]]
            return None
        if t == 'int':
            return ('int', o[1])
        if t == 'bits':
            return ('bits', o[1], o[2])
        if t == 'bool':
            return ('bool', o[1])
        if t == 'cap':
            return ('cap', args[o[1][4:]][1])
        if t == 'prim':
            vs = [ev(a, rho) for a in o[2]]
            if any(v is None for v in vs):
                return None
            p = o[1]
            try:
                if p in ('add', 'sub', 'mul', 'lt', 'le', 'max'):
                    a, b = vs
                    if a[0] != 'int' or b[0] != 'int':
                        return None
                    return {'add': ('int', a[1] + b[1]), 'sub': ('int', a[1] - b[1]), 'mul': ('int', a[1] * b[1]),
                            'lt': ('bool', a[1] < b[1]), 'le': ('bool', a[1] <= b[1]), 'max': ('int', max(a[1], b[1]))}[p]
                if p == 'eq':
                    a, b = vs
                    # row 511: int-only, as L1's `.eq, [.int a, .int b]` (l1/VIRL1/L1.lean); it accepted two bools, which L1 refuses
                    return ('bool', a == b) if a[0] == b[0] == 'int' else None
                if p in ('and', 'or'):
                    a, b = vs
                    if a[0] != 'bool' or b[0] != 'bool':
                        return None
                    return ('bool', (a[1] and b[1]) if p == 'and' else (a[1] or b[1]))
                if p == 'not':
                    return ('bool', not vs[0][1]) if vs[0][0] == 'bool' else None
            except Exception:
                return None
            return None
        if t == 'code':
            return ('code', o[1], o[2], o[3])
        if t == 'pair':
            a, b = ev(o[1], rho), ev(o[2], rho)
            return None if a is None or b is None else ('pair', a, b)
        if t in ('fst', 'snd'):
            v = ev(o[1], rho)
            if v is None or v[0] != 'pair':
                return None
            return v[1] if t == 'fst' else v[2]
        return None

    H, R = dict(store['H']), dict(store['R'])
    state = ('run', prog, [], [])
    for step in range(fuel):
        _, c, rho, k = state
        t = c[0]
        if t == 'ret':
            v = ev(c[1], rho)
            if v is None:
                return ('stuck', 'ret operand', step)
            if not k:
                return ('done', v, step, {'H': H, 'R': R})
            (c2, rho2, nm) = k[0]
            state = ('run', c2, [(nm, v)] + rho2, k[1:])
        elif t == 'letE':
            state = ('run', c[1], rho, [(c[3], rho, c[2])] + k)
        elif t == 'letOp':
            vs = [ev(a, rho) for a in c[2]]
            op = c[1]
            if any(v is None for v in vs):
                return ('stuck', 'letOp operand', step)
            if isinstance(op, tuple):   # D9: a layer operator, by mop_apply (MOp.apply); a §3 condition is L2's FAULT
                res = mop_apply(op[1], vs)
                if res[0] == 'fault':
                    return ('stuck', 'arith fault %s' % (op[1],), step)
                if res[0] != 'ok':
                    return ('stuck', 'letOp %s on %r' % (op[1], vs), step)
                r = res[1]
            elif op == 'alloc' and vs[0][0] == 'int' and vs[0][1] > 0:
                ends = [b + n for b, n in R.items()]
                p = max(ends + [0])
                for j in range(vs[0][1]):
                    H[p + j] = 0
                R[p] = vs[0][1]
                r = ('cap', p)
            elif op == 'load' and len(vs) == 2 and vs[0][0] == 'cap' and vs[1][0] == 'int':
                p, i = vs[0][1], vs[1][1]
                if p not in R or not (0 <= i < R[p]):
                    return ('stuck', 'load index fault p=%d i=%d' % (p, i), step)
                r = ('int', H[p + i])
            elif op == 'store' and len(vs) == 3 and vs[0][0] == 'cap' and vs[1][0] == 'int' and vs[2][0] == 'int':
                p, i = vs[0][1], vs[1][1]
                if p not in R or not (0 <= i < R[p]):
                    return ('stuck', 'store index fault p=%d i=%d' % (p, i), step)
                H[p + i] = vs[2][1]
                r = ('cap', p)
            elif op == 'free' and vs[0][0] == 'cap' and vs[0][1] in R:
                p = vs[0][1]
                for j in range(R[p]):
                    H.pop(p + j, None)
                del R[p]
                r = ('int', 0)
            else:
                return ('stuck', 'letOp %s' % op, step)
            state = ('run', c[4], [(c[3], r)] + rho, k)
        elif t == 'app':
            f, x = ev(c[1], rho), ev(c[2], rho)
            if f is None or x is None or f[0] != 'code':
                return ('stuck', 'app (the canonical fault, or a non-code callee)', step)
            names = f[2]
            rho2 = [(names[0], x)] + ([(names[1], f)] if f[1] else [])
            state = ('run', f[3], rho2, k)
        elif t == 'ite':
            v = ev(c[1], rho)
            if v is None or v[0] != 'bool':
                return ('stuck', 'ite', step)
            state = ('run', c[2] if v[1] else c[3], rho, k)
        else:
            return ('stuck', 'unknown %s' % t, step)
    return ('fuel', fuel)


# ---------------------------------------------------------------- CLI and selftest
def main(argv):
    if argv[1:2] == ['--selftest']:
        return selftest()
    if len(argv) < 2:
        print(__doc__)
        return 2
    f = argv[1]
    try:
        prog, info, table = translate(open(f).read(), poison='--poison' in argv, layer='--layer' in argv,
                                      nodefault='--no-default' in argv, movechk='--movechk' in argv,
                                      movechk_join='--movechk-join' in argv, capvar='--cap-var' in argv,
                                      framecap='--frame-cap' in argv, heapcap='--heap-cap' in argv, outtag='--out-tag' in argv,
                                      gepchain='--gep-chain' in argv,
                                      poison_join='--poison-join' in argv,
                                      movechk_formed='--movechk-formed' in argv,
                                      intag=int(argv[argv.index('--in-tag') + 1]) if '--in-tag' in argv else 0,
                                      retheap='--ret-heap' in argv,
                                      oneregion=argv[argv.index('--one-region') + 1] if '--one-region' in argv else None,
                                      ptreq='--ptr-eq' in argv, intphi='--int-phi' in argv, liveload='--live-load' in argv,
                                      voidret='--void-ret' in argv, boolnot='--bool-not' in argv)
    except Reject as e:
        print('REJECTED %s: %s' % (f, e))
        return 3
    print('ACCEPTED %s: fn=%s blocks=%d layout=%s promoted=%s arrays=%s ptr_slots=%s undef_passed=%s' % (
        f, info['fname'], len(info['labels']), [n for _, n in info['layout']], info['slots'], info['arrays'],
        info['ptr_slots'], info['undef_passed']) + (' assumed_nonnull=%s' % info['assumed_nonnull'] if 'assumed_nonnull' in info else '')
          + (' movechk=%s' % info['movechk'] if 'movechk' in info else '')
          + (' movechk_formed=%s' % info['movechk_formed'] if 'movechk_formed' in info else '')
          + (' intag=%s' % info['intag'] if 'intag' in info else '')
          + (' oneregion=%s' % info['oneregion'] if 'oneregion' in info else '')
          + (' voidret=%s' % info['voidret'] if 'voidret' in info else '')
          + (' boolnot=%s' % info['boolnot'] if 'boolnot' in info else ''))
    if '--lean' in argv:
        out = argv[argv.index('--lean') + 1]
        name = argv[argv.index('--name') + 1] if '--name' in argv else 'tProg'
        open(out, 'w').write(lean_file(prog, info, name))
    if '--table' in argv:
        with open(argv[argv.index('--table') + 1], 'w') as fh:
            fh.write('block\tinstr\tline\tcol\ttext\n')
            for r in table:
                fh.write('%s\t%d\t%d\t%d\t%s\n' % r)
    return 0


def selftest():
    import itertools
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    obj = os.path.join(here, '..', 'object')
    fails = []

    def expect(cond, msg):
        if not cond:
            fails.append(msg)
    src = open(os.path.join(obj, 'sum_copy.O0.ll')).read()
    # A1 accepts the green -O0 file, promoting exactly the four scalar slots and keeping buf as memory (BF1's shape)
    prog, info, _ = translate(src)
    expect(info['slots'] == ['src.addr', 'n.addr', 's', 'i'] and info['arrays'] == [('buf', 16)], 'A1 promotion %r %r' % (info['slots'], info['arrays']))
    # A2 each -O1 file is REJECTED at its llvm.smin call
    for f in ('sum_copy', 'plant_R1', 'plant_R2'):
        try:
            translate(open(os.path.join(obj, f + '.O1.ll')).read()); expect(False, 'A2 %s.O1 accepted' % f)
        except Reject as e:
            expect('llvm.smin' in str(e), 'A2 %s.O1 rejected for another reason: %s' % (f, e))
    # A3 planted constructs outside the subset are REJECTED (red arms)
    for old, new, why in (('add nsw i32 %10, 1', 'add i32 %10, 1', 'without nsw'),
                          ('store i32 0, ptr %s', 'store i32 0, ptr %s\n  %esc = getelementptr inbounds i8, ptr %s, i64 0', 'escapes')):
        assert old in src, old
        try:
            translate(src.replace(old, new, 1)); expect(False, 'A3 plant %r accepted' % why)
        except Reject as e:
            expect(why in str(e), 'A3 plant %r rejected for another reason: %s' % (why, e))
    # A3b (row 501): the 'unsigned' plant (sum_copy's loop test `i < n` as icmp ULT) was a red arm while T rejected unsigned
    # compares. T now models them exactly, so the plant is ACCEPTED and must mean what C means: at n = -1 the loop bound is
    # 4294967295 unsigned, so the run FAULTS at the first out-of-region access (src[16]); at n = 5 it sums 1..5.
    upl = translate(src.replace('icmp slt', 'icmp ult', 1))[0]
    s16 = {'H': {j: j + 1 for j in range(16)}, 'R': {0: 16}}
    r = interp(upl, {'src': ('cap', 0), 'n': -1}, s16)
    expect(r[0] == 'stuck' and 'index fault' in r[1], 'A3b unsigned plant n=-1 must fault at an index: %r' % (r[:2],))
    r = interp(upl, {'src': ('cap', 0), 'n': 5}, s16)
    expect(r[0] == 'done' and r[1] == ('int', 15), 'A3b unsigned plant n=5: %r' % (r[:2],))
    # A5 (row 470, T's listed gap): a promoted slot read on a path with no dominating store is REJECTED, never read as a placeholder
    und = re.sub(r'\n  store i32 0, ptr %s, align 4[^\n]*', '', src, count=1)
    assert und != src
    try:
        translate(und); expect(False, 'A5 an undefined read of %s accepted')
    except Reject as e:
        expect('undefined' in str(e), 'A5 rejected for another reason: %s' % e)
    # A6 (row 474, the brief's refuter probes R1 A1 / R4 H4): each construct must be REJECTED, never given a clean-running term
    probes = [('load i32 through an i8 region', '%5 = load i8, ptr %arrayidx,', '%5 = load i32, ptr %arrayidx,', 'width'),
              ('i32-scaled GEP into an i8 region', 'getelementptr inbounds i8, ptr %3, i64 %idxprom,', 'getelementptr inbounds i32, ptr %3, i64 %idxprom,', 'scale'),
              ('an i8 constant outside 0..255', 'store i8 %5, ptr %arrayidx3,', 'store i8 -1, ptr %arrayidx3,', 'i8 constant'),
              ('a GEP of a GEP', '%5 = load i8, ptr %arrayidx,', '%ax2 = getelementptr inbounds i8, ptr %arrayidx, i64 0\n  %5 = load i8, ptr %ax2,', 'GEP of a GEP')]
    for what, old_, new_, why in probes:
        assert old_ in src, old_
        try:
            translate(src.replace(old_, new_, 1)); expect(False, 'A6 %s accepted' % what)
        except Reject as e:
            expect(why in str(e), 'A6 %s rejected for another reason: %s' % (what, e))
    # A6b (row 504): A6's 'sext from i8' plant moves here, as A3's 'unsigned' plant moved to A3b. T's sext i8 is exact now, so the
    # plant is ACCEPTED, and the clean-running term R1 A1 / R4 H4 feared is CHECKED rather than refused: summed over 5 cells of byte b,
    # it must give 5 times the native sx8 value for (b, 0), read from probes/int/sx8.native.txt.
    nat = {(int(r_[0]), int(r_[1])): int(r_[3]) for r_ in (l.split() for l in open(os.path.join(here, '..', 'probes', 'int', 'sx8.native.txt')).read().splitlines() if l.strip())}
    try:
        ps = translate(src.replace('%conv = zext i8 %8 to i32,', '%conv = sext i8 %8 to i32,', 1))[0]
        for b_ in (1, 127, 128, 200, 255):
            r = interp(ps, {'src': ('cap', 0), 'n': 5}, {'H': {j: b_ for j in range(16)}, 'R': {0: 16}})
            expect(r[0] == 'done' and r[1] == ('int', 5 * nat[(b_, 0)]), 'A6b sext plant b=%d must sum to %d: %r' % (b_, 5 * nat[(b_, 0)], r[:2]))
    except Reject as e:
        expect(False, 'A6b sext plant rejected: %s' % e)
    # A7 (row 474, R2's surviving mutants): buf's bound must be exercised. plant_R2 at n = 17 with a 17-cell src must stick at the store
    # into buf at index 16 (buf is the second region, base 17)
    st17 = {'H': {j: 7 for j in range(17)}, 'R': {0: 17}}
    p2, _, _ = translate(open(os.path.join(obj, 'plant_R2.O0.ll')).read())
    r = interp(p2, {'src': ('cap', 0), 'n': 17}, st17)
    expect(r[0] == 'stuck' and 'store index fault p=17 i=16' in r[1], 'A7 plant_R2 n=17 must fault at buf[16]: %r' % (r,))
    # A8 (row 474, refuter HIGH 3, temporal safety): each temporal-bug shape, as clang -O0 emits it from probes/temporal/*.c (CMD.txt's
    # O0 line), is REJECTED for its own construct. The two escape probes carry a CONTROL: with only the escaping line changed, T no
    # longer rejects for that reason, so the rejection is caused by the escape, not by something else in the file.
    tp = os.path.join(here, '..', 'probes', 'temporal')
    for f, why, line, repl in (('ret_local', 'a pointer used as a value', 'ret ptr %arraydecay', 'ret i32 0'),
                               ('store_local_addr', 'a pointer used as a value', '  store ptr %arraydecay, ptr %0', None),
                               ('malloc_free_use', 'holds call', None, None),
                               ('free_realloc', 'holds call', None, None)):
        ll = open(os.path.join(tp, f + '.O0.ll')).read()
        try:
            translate(ll); expect(False, 'A8 %s accepted' % f)
        except Reject as e:
            expect(why in str(e), 'A8 %s rejected for another reason: %s' % (f, e))
        if line is not None:
            assert line in ll, line
            ctl = ll.replace(line, repl, 1) if repl is not None else '\n'.join(l for l in ll.split('\n') if not l.startswith(line))
            try:
                translate(ctl)
            except Reject as e:
                expect(why not in str(e), 'A8 %s control still rejected for the escape: %s' % (f, e))
    # A9 (row 474, uninitialised i8 cells, --poison): probes/uninit/read_unwritten.c reads buf[1] after writing only buf[0]. The
    # default term reads L2's zero-fill and FINISHES (the stated limit). The poisoned term FAULTS at the range check. Under poison the
    # green program's results are unchanged and plant_R1 still faults (poison adds a fault, never removes one).
    un = open(os.path.join(here, '..', 'probes', 'uninit', 'read_unwritten.O0.ll')).read()
    r = interp(translate(un)[0], {'n': 3}, {'H': {}, 'R': {}})
    expect(r[0] == 'done' and r[1] == ('int', 0), 'A9 default must read the zero-fill: %r' % (r[:2],))
    r = interp(translate(un, poison=True)[0], {'n': 3}, {'H': {}, 'R': {}})
    expect(r[0] == 'stuck' and 'canonical fault' in r[1], 'A9 poison must fault on the unwritten read: %r' % (r[:2],))
    pz = translate(src, poison=True)[0]
    stp = {'H': {j: j + 1 for j in range(16)}, 'R': {0: 16}}
    for n_, want in ((5, 15), (99, sum(range(1, 17))), (0, 0), (-3, 0)):
        r = interp(pz, {'src': ('cap', 0), 'n': n_}, stp)
        expect(r[0] == 'done' and r[1] == ('int', want), 'A9 poisoned green n=%d: %r' % (n_, r[:2]))
    r = interp(translate(open(os.path.join(obj, 'plant_R1.O0.ll')).read(), poison=True)[0], {'src': ('cap', 0), 'n': 16}, stp)
    expect(r[0] == 'stuck' and 'index fault' in r[1], 'A9 poisoned plant_R1 n=16 must still fault: %r' % (r,))
    # A10 (council 11-29 Q-2 (f), row 493): probes/int/copy_len.c widens a signed n as UNSIGNED (zext i32 -> i64) and then tests
    # `len < 0`, which is always false on the machine. T holds an iN value (N >= 16) as its signed reading, so a zext that is the
    # identity keeps -1 and takes the early return: the run FINISHES where the native run (ASan) faults reading src[16]. With an
    # exact zext (v + 2^N when v < 0) the run must FAULT at an index for every n < 0, and agree on the native values for n >= 0.
    cl = translate(open(os.path.join(here, '..', 'probes', 'int', 'copy_len.O0.ll')).read())[0]
    s7 = {'H': {j: 7 for j in range(16)}, 'R': {0: 16}}
    for n_ in (-1, -3, -2 ** 31):
        r = interp(cl, {'src': ('cap', 0), 'n': n_}, s7)
        expect(r[0] == 'stuck' and 'index fault' in r[1], 'A10 copy_len n=%d must fault at an index (native ASan READ): %r' % (n_, r[:2]))
    for n_, want in ((5, 35), (16, 112), (99, 112), (0, 0)):
        r = interp(cl, {'src': ('cap', 0), 'n': n_}, s7)
        expect(r[0] == 'done' and r[1] == ('int', want), 'A10 copy_len n=%d: %r' % (n_, r[:2]))
    # A11 (row 498): probes/int/zext_bool.c uses a comparison's result as an int (`b = (x < y); return b + 1`), so clang emits
    # `zext i1 %cmp to i32`. C gives 0 or 1. A zext that passes the bool through leaves `add` a bool operand and the run sticks
    # where the native run returns 1 or 2. The exact zext from i1 is `if v then 1 else 0`.
    zb = translate(open(os.path.join(here, '..', 'probes', 'int', 'zext_bool.O0.ll')).read())[0]
    for x_, y_, want in ((1, 2, 2), (2, 1, 1), (5, 5, 1), (-2 ** 31, 2 ** 31 - 1, 2)):
        r = interp(zb, {'x': x_, 'y': y_}, {'H': {}, 'R': {}})
        expect(r[0] == 'done' and r[1] == ('int', want), 'A11 zext_bool x=%d y=%d must return %d: %r' % (x_, y_, want, r[:2]))
    # A12 (row 501): probes/int/ucmp.c compares two int32 values as UNSIGNED (icmp ult/ule/ugt/uge). T holds an i32 value as its
    # signed reading, so -1 must compare as 4294967295. The expected column was read from the native -O0 binary on these inputs.
    try:
        uc = translate(open(os.path.join(here, '..', 'probes', 'int', 'ucmp.O0.ll')).read())[0]
        for x_, y_, want in ((1, 2, 3), (2, 1, 12), (5, 5, 10), (-1, 16, 12), (16, -1, 3), (-2 ** 31, 2 ** 31 - 1, 12),
                             (-1, -2, 12), (0, -1, 3)):
            r = interp(uc, {'x': x_, 'y': y_}, {'H': {}, 'R': {}})
            expect(r[0] == 'done' and r[1] == ('int', want), 'A12 ucmp x=%d y=%d must return %d: %r' % (x_, y_, want, r[:2]))
    except Reject as e:
        expect(False, 'A12 ucmp rejected: %s' % e)
    # A13 (row 504): probes/int/sx8.c reads a signed char from a byte region, so clang emits `sext i8 %1 to i32`. T holds an i8
    # value as its cell value 0..255, so the exact sext is v - 256 when v >= 128. The expected column is the native -O0 ASan binary's
    # output on these inputs, kept in probes/int/sx8.native.txt and read from there, never typed here.
    try:
        sx = translate(open(os.path.join(here, '..', 'probes', 'int', 'sx8.O0.ll')).read())[0]
        rows = [l.split() for l in open(os.path.join(here, '..', 'probes', 'int', 'sx8.native.txt')).read().splitlines() if l.strip()]
        expect(len(rows) == 12, 'A13 sx8 native table has %d rows, not 12' % len(rows))
        for b_, n_, _arrow, want in rows:
            r = interp(sx, {'src': ('cap', 0), 'n': int(n_)}, {'H': {0: int(b_)}, 'R': {0: 1}})
            expect(r[0] == 'done' and r[1] == ('int', int(want)), 'A13 sx8 b=%s n=%s must return %s: %r' % (b_, n_, want, r[:2]))
    except Reject as e:
        expect(False, 'A13 sx8 rejected: %s' % e)
    # A14 (row 516, PREDICTIONS-T-PHI): probes/int/land.c and lor.c are C's && and ||, which clang -O0 merges with an i1 phi. In
    # both modes T must accept them, and the interpreter must answer C's rule, computed here from the inputs (1 or 0, as an int32).
    C_RULE = {'land': lambda a, b: int(a > 0 and b > 0), 'lor': lambda a, b: int(a > 0 or b > 0)}
    for nm, rule in C_RULE.items():
        for lay in (False, True):
            try:
                pp = translate(open(os.path.join(here, '..', 'probes', 'int', nm + '.O0.ll')).read(), layer=lay)[0]
            except Reject as e:
                expect(False, 'A14 %s (layer=%s) rejected: %s' % (nm, lay, e))
                continue
            for a, b in [(1, 1), (1, 0), (0, 1), (-1, -1), (-5, 7), (7, -5)]:
                r = interp(pp, {'a': a, 'b': b}, {'H': {}, 'R': {}})
                want = ('bits', 32, rule(a, b)) if lay else ('int', rule(a, b))
                expect(r[0] == 'done' and r[1] == want, 'A14 %s(%d, %d) layer=%s must be %r: %r' % (nm, a, b, lay, want, r[:2]))
    # A4 the reference interpreter: the green program sums; plant_R1 faults at n=16 with a 16-cell src
    st = {'H': {j: j + 1 for j in range(16)}, 'R': {0: 16}}
    r = interp(prog, {'src': ('cap', 0), 'n': 5}, st)
    expect(r[0] == 'done' and r[1] == ('int', 15), 'A4 green n=5: %r' % (r[:2],))
    r = interp(prog, {'src': ('cap', 0), 'n': 99}, st)
    expect(r[0] == 'done' and r[1] == ('int', sum(range(1, 17))), 'A4 green n=99 clamps: %r' % (r[:2],))
    p1, _, _ = translate(open(os.path.join(obj, 'plant_R1.O0.ll')).read())
    r = interp(p1, {'src': ('cap', 0), 'n': 16}, st)
    expect(r[0] == 'stuck' and 'index fault' in r[1], 'A4 plant_R1 n=16 must fault: %r' % (r,))
    # A15-A17 (row 531, PREDICTIONS-T-ADLER TA1): adler32_z's three constructs, one fixture each (probes/adler/, clang -O0 by the
    # object's CMD.txt). T at 2e88ea1 REJECTS each (tools/check_t_adler.py on it: the red). The values are C's on the same bytes.
    Hs = {j: (37 * j + 11) % 256 for j in range(16)}
    pa = os.path.join(here, '..', 'probes', 'adler')
    for nm, runs in (('c1_move', [({'n': n_}, sum(Hs[j] for j in range(max(n_, 0)))) for n_ in (0, 1, 5, 16)]),   # A15 C1
                     ('c2_null', [({}, Hs[0])]),                                                                     # A16 C2
                     ('c3_nuw', [({'i': i_}, Hs[i_]) for i_ in (0, 3, 15)])):                                       # A17 C3
        try:
            pp = translate(open(os.path.join(pa, nm + '.O0.ll')).read())[0]
            for a_, want in runs:
                r = interp(pp, dict(a_, p=('cap', 0)), {'H': dict(Hs), 'R': {0: 16}})
                expect(r[0] == 'done' and r[1] == ('int', want), 'A15-17 %s %r must be %d: %r' % (nm, a_, want, r[:2]))
        except Reject as e:
            expect(False, 'A15-17 %s rejected: %s' % (nm, e))
    # A18 (row 536, PREDICTIONS-T-MOVECHK MC2): probes/movechk's three fixtures. Under movechk, in every mode, a move that leaves
    # [0, 16] (C's rule, one past the end included) FAULTS at its probe (o' - 1); mc_edge (16, then 15) reads cell 15. Without the
    # flag, each reads the cell its final offset names (today's term). The expectation is walked from each fixture's C source.
    pm = os.path.join(here, '..', 'probes', 'movechk')
    for nm in ('mc_out', 'mc_neg', 'mc_edge'):
        o_, fault = 0, None
        for sg, k_ in re.findall(r'p ([+-])= (\d+);', open(os.path.join(pm, nm + '.c')).read()):
            o_ += int(k_) if sg == '+' else -int(k_)
            if fault is None and not (0 <= o_ <= 16):
                fault = o_ - 1
        ll = open(os.path.join(pm, nm + '.O0.ll')).read()
        for mode in itertools.product((False, True), repeat=3):
            for mc in (False, True):
                try:
                    r = interp(translate(ll, *mode, movechk=mc)[0], {'p': ('cap', 0)}, {'H': dict(Hs), 'R': {0: 16}})
                except Reject as e:
                    expect(False, 'A18 %s %r rejected: %s' % (nm, mode, e))
                    continue
                if mc and fault is not None:
                    expect(r[0] == 'stuck' and 'load index fault p=0 i=%d' % fault in r[1], 'A18 %s %r must fault at %d: %r' % (nm, mode, fault, r[:2]))
                else:
                    expect(r[0] == 'done' and r[1][-1] == Hs[o_], 'A18 %s %r movechk=%s must read cell %d: %r' % (nm, mode, mc, o_, r[:2]))
    # A19 (row 535, PREDICTIONS-T-STRLCPY SL2): probes/strlcpy. C4: c4_copy (p moves n times; q = p; p = q; *q + *p) gives
    # 2 * cell[n]. C5: c5_diff (cell 5 = 0; p steps while n > 0 && *p; p - q) gives min(n, 5). A difference across two regions
    # (c5_cross) and one on i32 cells (c5_wide) are REFUSED. Every mode.
    ps = os.path.join(here, '..', 'probes', 'strlcpy')
    H5 = dict(Hs)
    H5[5] = 0
    for nm, h_, cases, why in (('c4_copy', Hs, [(n_, 2 * Hs[n_]) for n_ in (0, 3, 15)], None),
                               ('c5_diff', H5, [(n_, min(n_, 5)) for n_ in (0, 3, 5, 9, 16)], None),
                               ('c5_cross', Hs, [], 'two regions'), ('c5_wide', Hs, [], 'i32')):
        ll = open(os.path.join(ps, nm + '.O0.ll')).read()
        for mode in itertools.product((False, True), repeat=3):
            try:
                pp = translate(ll, *mode)[0]
            except Reject as e:
                expect(why is not None and why in str(e), 'A19 %s %r rejected: %s' % (nm, mode, e))
                continue
            expect(why is None, 'A19 %s %r accepted; must be refused (%s)' % (nm, mode, why))
            for n_, want in cases:
                r = interp(pp, {'p': ('cap', 0), 'n': n_}, {'H': dict(h_), 'R': {0: 16}})
                expect(r[0] == 'done' and r[1][-1] == want, 'A19 %s %r n=%d must be %d: %r' % (nm, mode, n_, want, r[:2]))
    # A20 (row 557, PREDICTIONS-T-GLOBAL TG2-TG5): the ORIGINAL crc32_z (zlib's global crc_table) is ACCEPTED in every layer mode,
    # and its term equals V1's (the table a parameter) after the dispatcher's name; non-layer modes still refuse at the i64 xor. Its
    # emitted initializer is crc32.h's table (unsigned). A store into the global, a mutable global and a name clash are REFUSED.
    oc = os.path.join(here, '..', 'object-CRC32')
    orig = open(os.path.join(oc, 'crc32_z.O0.ll')).read()
    v1src = open(os.path.join(oc, 'crc32_z_V1.O0.ll')).read()
    hh = open(os.path.join(oc, 'crc32.h.upstream')).read().split('\n')
    ztab = [int(x_, 16) for x_ in re.findall(r'0x[0-9a-f]+', '\n'.join(hh[4:57]))]
    for mode in itertools.product((False, True), repeat=3):
        for mc in (False, True):
            try:
                po, io, _ = translate(orig, *mode, movechk=mc)
            except Reject as e:
                expect(not mode[1] and 'xor' in str(e), 'A20 crc32_z %r movechk=%s rejected: %s' % (mode, mc, e))
                continue
            expect(mode[1], 'A20 crc32_z %r accepted in a non-layer mode' % (mode,))
            pv1, iv1, _ = translate(v1src, *mode, movechk=mc)
            expect(lean_file(po, io, 'X').split('def X_body')[1] == lean_file(pv1, iv1, 'X').split('def X_body')[1],
                   'A20 crc32_z %r movechk=%s: its term differs from V1\'s' % (mode, mc))
            expect(io.get('globals') == [('crc_table', 'i32', ztab)], 'A20 crc32_z %r: the initializer is not crc32.h\'s table' % (mode,))
    plant_st = re.sub(r'(%arrayidx = getelementptr [^\n]*@crc_table[^\n]*\n)', r'\1  store i32 0, ptr %arrayidx, align 4\n', orig, count=1)
    for nm, src_, why in (('a store into the global', plant_st, 'read-only global'),
                          ('a mutable global', orig.replace('@crc_table = internal constant', '@crc_table = internal global'), 'not constant'),
                          ('a name clash', re.sub(r'%buf(?![\w])', '%crc_table', orig), 'clashes')):
        expect(src_ != orig, 'A20 plant %s did not change the source' % nm)
        try:
            translate(src_, layer=True)
            expect(False, 'A20 %s accepted; must be refused (%s)' % (nm, why))
        except Reject as e:
            expect(why in str(e), 'A20 %s refused for another reason: %s' % (nm, e))
    # A21 (row 558, PREDICTIONS-T-MOVECHK-DUP TJ2-TJ3): movechk_join emits each moving-slot probe BEFORE one copy of the rest. On every
    # A18 fixture and mode its outcome equals movechk's (the same done value, or stuck at the same probe). crc32_z_V1's and the
    # original crc32_z's join terms are at most twice their non-movechk terms, and V1's join term computes the bitwise CRC-32.
    for nm in ('mc_out', 'mc_neg', 'mc_edge'):
        ll = open(os.path.join(pm, nm + '.O0.ll')).read()
        for mode in itertools.product((False, True), repeat=3):
            try:
                rj = interp(translate(ll, *mode, movechk_join=True)[0], {'p': ('cap', 0)}, {'H': dict(Hs), 'R': {0: 16}})
                rm = interp(translate(ll, *mode, movechk=True)[0], {'p': ('cap', 0)}, {'H': dict(Hs), 'R': {0: 16}})
            except Exception as e:
                expect(False, 'A21 %s %r: %s: %s' % (nm, mode, type(e).__name__, e))
                continue
            expect(rj[:2] == rm[:2], 'A21 %s %r: join %r, movechk %r' % (nm, mode, rj[:2], rm[:2]))

    def crc_ref(c, data):
        c = (~c) & 0xffffffff
        for b_ in data:
            c ^= b_
            for _ in range(8):
                c = (c >> 1) ^ (ztab[128] if c & 1 else 0)
        return c ^ 0xffffffff
    for f_, src_ in (('crc32_z_V1', v1src), ('crc32_z', orig)):
        try:
            p0, i0, _ = translate(src_, layer=True, nodefault=True)
            pj, ij, _ = translate(src_, layer=True, nodefault=True, movechk_join=True)
        except Exception as e:
            expect(False, 'A21 %s: %s: %s' % (f_, type(e).__name__, e))
            continue
        base, sz = len(lean_file(p0, i0, 'X')), len(lean_file(pj, ij, 'X'))
        expect(sz <= 2 * base, 'A21 %s: the join term is %d B > 2 x %d B' % (f_, sz, base))
        if f_ == 'crc32_z_V1':
            for n_ in range(0, 21):
                for c_ in (0, 0xffffffff):
                    data = [(37 * i_ + 11) % 256 for i_ in range(n_)]
                    H_ = {j_: data[j_] for j_ in range(n_)}
                    H_.update({1000 + j_: ztab[j_] for j_ in range(256)})
                    r = interp(pj, {'crc': c_, 'buf': ('cap', 0), 'len': n_, 'crc_table': ('cap', 1000)},
                               {'H': H_, 'R': {0: n_, 1000: 256}})
                    v_ = r[1][-1] if r[0] == 'done' and isinstance(r[1], tuple) else (r[1] if r[0] == 'done' else None)
                    expect(v_ == crc_ref(c_, data), 'A21 crc32_z_V1 join n=%d crc=%#x: %r, reference %#x' % (n_, c_, r[:2], crc_ref(c_, data)))
    # A22 (row 564, PREDICTIONS-T-CAPVAR TC2-TC4): under capvar, crc32_z's and crc32_z_V1's layer terms carry NO cap constant and NO
    # memory op whose cap operand is not a variable, and V1's capvar term computes the bitwise CRC-32 on A21's 42 inputs.
    def cv_count(o, acc):
        if isinstance(o, tuple):
            if len(o) >= 2 and o[0] == 'cap' and isinstance(o[1], str):
                acc[0] += 1
            if len(o) == 5 and o[0] == 'letOp' and o[1] in ('load', 'store', 'free') and not (
                    isinstance(o[2][0], tuple) and o[2][0][0] == 'var'):
                acc[1] += 1
            for x_ in o:
                cv_count(x_, acc)
        elif isinstance(o, list):
            for x_ in o:
                cv_count(x_, acc)
        return acc
    for f_, src_ in (('crc32_z_V1', v1src), ('crc32_z', orig)):
        for mj_ in (False, True):
            try:
                pc, ic, _ = translate(src_, layer=True, nodefault=True, movechk_join=mj_, capvar=True)
            except Exception as e:
                expect(False, 'A22 %s join=%s: %s: %s' % (f_, mj_, type(e).__name__, e))
                continue
            cc_, nv_ = cv_count(pc, [0, 0])
            expect(cc_ == 0 and nv_ == 0, 'A22 %s join=%s: %d cap constants, %d non-variable cap operands' % (f_, mj_, cc_, nv_))
            if f_ == 'crc32_z_V1':
                for n_ in range(0, 21):
                    for c_ in (0, 0xffffffff):
                        data = [(37 * i_ + 11) % 256 for i_ in range(n_)]
                        H_ = {j_: data[j_] for j_ in range(n_)}
                        H_.update({1000 + j_: ztab[j_] for j_ in range(256)})
                        r = interp(pc, {'crc': c_, 'buf': ('cap', 0), 'len': n_, 'crc_table': ('cap', 1000)},
                                   {'H': H_, 'R': {0: n_, 1000: 256}})
                        v_ = r[1][-1] if r[0] == 'done' and isinstance(r[1], tuple) else (r[1] if r[0] == 'done' else None)
                        expect(v_ == crc_ref(c_, data), 'A22 crc32_z_V1 capvar join=%s n=%d crc=%#x: %r' % (mj_, n_, c_, r[:2]))
    # A23 (row 593, PREDICTIONS-T-FRAMECAP FC3): under framecap, sum_copy's layer/no-default/capvar term has no alloc and no free,
    # its Γ₀ caps are src and buf, and buf's state slot holds a cap at every jump: CAP_buf in the entry tuple, never an int constant.
    pf, if_, _ = translate(src, layer=True, nodefault=True, capvar=True, framecap=True)
    kb = [n for _, n in if_['layout']].index('buf')
    nmem, slots23 = {'alloc': 0, 'free': 0}, []

    def walk23(o):
        if isinstance(o, tuple):
            if len(o) == 5 and o[0] == 'letOp' and o[1] in nmem:
                nmem[o[1]] += 1
            if len(o) == 3 and o[0] == 'pair' and o[1][0] == 'int' and isinstance(o[2], tuple) and o[2][0] == 'pair':
                rest = o[2]
                for _ in range(kb):
                    rest = rest[2] if isinstance(rest, tuple) and rest[0] == 'pair' else None
                    if rest is None:
                        break
                if rest is not None and rest[0] == 'pair':
                    slots23.append(rest[1])
            for x in o:
                walk23(x)
        elif isinstance(o, list):
            for x in o:
                walk23(x)
    walk23(pf)
    expect(nmem == {'alloc': 0, 'free': 0}, 'A23 framecap sum_copy alloc/free letOps: %r' % (nmem,))
    expect(sorted(if_.get('capvar', [])) == ['ARG_buf', 'ARG_src'], 'A23 framecap sum_copy caps: %r' % (if_.get('capvar'),))
    expect(('var', 'CAP_buf') in slots23 and not any(s_[0] == 'int' for s_ in slots23) and len(slots23) >= 2,
           'A23 framecap buf slot at the jumps: %r' % (slots23,))
    # A23b (FC4): the frame term computes what the alloc term computes, on a frame pre-filled with junk (171), for n in -2..20 and
    # three data patterns; plant_R1 (n = 16) and plant_R2 (n = 17) still stop at a STORE index fault under the frame.
    pa = translate(src, layer=True, nodefault=True, capvar=True)[0]
    for pat in (lambda j: j + 1, lambda j: 255 - j, lambda j: (37 * j + 11) % 256):
        for n_ in range(-2, 21):
            Hf = {j: pat(j) for j in range(16)}
            Hf.update({100 + j: 171 for j in range(16)})
            rf = interp(pf, {'src': ('cap', 0), 'buf': ('cap', 100), 'n': n_}, {'H': Hf, 'R': {0: 16, 100: 16}})
            ra = interp(pa, {'src': ('cap', 0), 'n': n_}, {'H': {j: pat(j) for j in range(16)}, 'R': {0: 16}})
            expect(rf[0] == 'done' and ra[0] == 'done' and rf[1] == ra[1], 'A23b framecap n=%d: %r vs %r' % (n_, rf[:2], ra[:2]))
    for f_, n_ in (('plant_R1', 16), ('plant_R2', 17)):
        psrc = open(os.path.join(obj, f_ + '.O0.ll')).read()
        pp = translate(psrc, layer=True, nodefault=True, capvar=True, framecap=True)[0]
        Hp = {j: j + 1 for j in range(32)}
        Hp.update({100 + j: 171 for j in range(16)})
        rp = interp(pp, {'src': ('cap', 0), 'buf': ('cap', 100), 'n': n_}, {'H': Hp, 'R': {0: 32, 100: 16}})
        expect(rp[0] == 'stuck' and 'store index fault' in rp[1], 'A23b framecap %s n=%d must fault at a store: %r' % (f_, n_, rp[:2]))
        pq = translate(psrc, layer=True, nodefault=True, capvar=True)[0]   # its alloc term, the same fault kind
        rq = interp(pq, {'src': ('cap', 0), 'n': n_}, {'H': {j: j + 1 for j in range(32)}, 'R': {0: 32}})
        expect(rq[0] == 'stuck' and 'store index fault' in rq[1], 'A23b alloc %s n=%d must fault at a store: %r' % (f_, n_, rq[:2]))
    # A23c (row 593, added after FC2's first run): framecap touches ARRAYS only. A file with a moving slot ('off') and no array
    # (adler32_z) translates identically with and without it. Its first cut seeded every non-param slot, 'off' included, with a
    # cap: t_unchanged.py read 1,440 runs differing where 320 were pinned, and A23/A23b (sum_copy has no moving slot) stayed green.
    asrc = open(os.path.join(here, '..', 'object-ADLER', 'adler32_z.O0.ll')).read()
    expect(translate(asrc, layer=True, nodefault=True, capvar=True) == translate(asrc, layer=True, nodefault=True, capvar=True,
                                                                                framecap=True), 'A23c framecap changed adler32_z (no array)')
    # A24 (row 708, PREDICTIONS-T-CROSSMOVE XM1/XM5): a CROSS MOVE stores into a ptr slot a gep of ANOTHER ptr slot's loaded pointer
    # (c-ares's `name = p + 1`). probes/crossmove's four fixtures over a 16-cell region; each one's expectation is WALKED from its
    # C source (`X = Y [+ K];`, `X += K;`, `X -= K;`, then `return *X [+ *Y];`): a slot that takes two regions is refused, and under
    # movechk the first MOVE (a gep, never a plain copy) whose new offset leaves [0, 16] faults at its probe (o' - 1). One expect per
    # run. Then object-CARES/cares_encode in every mode: accepted in the 8 layer modes, refused in the 8 non-layer modes at its trunc;
    # each accepted term writes RFC 1035 labels (a length byte, the label; then 0) and returns their count, or -1 past 63 bytes.
    px = os.path.join(here, '..', 'probes', 'crossmove')
    Hx = dict(Hs)
    Hx.update({100 + j: Hs[j] for j in range(16)})   # region r (xm_two) at 100, the same cells
    for nm in ('xm_fwd', 'xm_out', 'xm_edge', 'xm_two'):
        csrc = open(os.path.join(px, nm + '.c')).read()
        body = csrc[csrc.index('{') + 1:csrc.rindex('}')]
        at, fault, two, ret = {}, None, False, None
        for p_ in re.findall(r'const uint8_t \*(\w+)[,)]', csrc):
            at[p_] = (p_, 0)
        for st_ in [t.strip() for t in body.split(';') if t.strip()]:
            m_ = re.fullmatch(r'(?:const uint8_t \*)?(\w+) = (\w+)(?: ([+-]) (\d+))?', st_)
            m2 = re.fullmatch(r'(\w+) ([+-])= (\d+)', st_)
            mr = re.fullmatch(r'return \*(\w+)(?: \+ \*(\w+))?', st_)
            if m_:
                (rg, o0), mv = at[m_.group(2)], m_.group(3) is not None
                d, o1 = m_.group(1), o0 + (int(m_.group(4)) * (1 if m_.group(3) == '+' else -1) if mv else 0)
            elif m2:
                (rg, o0), mv, d = at[m2.group(1)], True, m2.group(1)
                o1 = o0 + int(m2.group(3)) * (1 if m2.group(2) == '+' else -1)
            elif mr:
                ret = [at[v_] for v_ in mr.groups() if v_]
                continue
            else:
                raise AssertionError('A24: %s.c has a statement the walker does not read: %r' % (nm, st_))
            if d in at and d not in ('p', 'r') and at[d][0] != rg or d in ('p', 'r') and rg != d:
                two = True
            at[d] = (rg, o1)
            if mv and fault is None and not (0 <= o1 <= 16):
                fault = o1 - 1
        ll = open(os.path.join(px, nm + '.O0.ll')).read()
        for mode in itertools.product((False, True), repeat=3):
            for mc in (False, True):
                try:
                    r = interp(translate(ll, *mode, movechk=mc)[0], {'p': ('cap', 0), 'r': ('cap', 100)},
                               {'H': dict(Hx), 'R': {0: 16, 100: 16}})
                except Reject as e:
                    expect(two and 'two regions' in str(e), 'A24 %s %r movechk=%s: %s' % (nm, mode, mc, e))
                    continue
                if two:
                    expect(False, 'A24 %s %r movechk=%s must be refused (two regions): %r' % (nm, mode, mc, r[:2]))
                elif mc and fault is not None:
                    expect(r[0] == 'stuck' and 'load index fault p=0 i=%d' % fault in r[1], 'A24 %s %r must fault at %d: %r' % (nm, mode, fault, r[:2]))
                else:
                    want = sum(Hs[o_] for _, o_ in ret)
                    expect(r[0] == 'done' and r[1][-1] == want, 'A24 %s %r movechk=%s must read %d: %r' % (nm, mode, mc, want, r[:2]))
    csrc = open(os.path.join(here, '..', 'object-CARES', 'cares_encode.O0.ll')).read()
    names = [b'ab.c', b'x', b'', b'a' * 63, b'a' * 64]
    for mode in itertools.product((False, True), repeat=3):
        for mc in (False, True):
            try:
                pe = translate(csrc, *mode, movechk=mc)[0]
            except Reject as e:
                expect(not mode[1] and 'trunc' in str(e), 'A24 cares_encode %r movechk=%s rejected: %s' % (mode, mc, e))
                continue
            if not mode[1]:
                expect(False, 'A24 cares_encode %r movechk=%s must be refused at its trunc' % (mode, mc))
                continue
            bad = []
            for nb in names:
                labels = nb.split(b'.') if nb else []
                enc = b''.join(bytes([len(l_)]) + l_ for l_ in labels) + b'\x00'
                want = -1 if any(len(l_) > 63 for l_ in labels) else len(enc)
                H = {j: 170 for j in range(len(nb) + 2)}
                H.update({1000 + j: b_ for j, b_ in enumerate(nb + b'\x00')})
                r = interp(pe, {'q0': ('cap', 0), 'name': ('cap', 1000)}, {'H': H, 'R': {0: len(nb) + 2, 1000: len(nb) + 1}})
                ok = r[0] == 'done' and r[1][0] == 'bits' and _sx(r[1][2], 32) == want and \
                    (want == -1 or bytes(r[3]['H'][j] % 256 for j in range(want)) == enc)
                if not ok:
                    bad.append((nb[:8], r[:2]))
            expect(not bad, 'A24 cares_encode %r movechk=%s: %r' % (mode, mc, bad))
    # A25 (row 730, PREDICTIONS-T-POISONJOIN PJ1-PJ2): poison_join tests a poisoned value as a STATEMENT, row 558's form
    # `letE (ite (0 <= v <= 255) (ret 0) (load [cap, -1]; ret 0)) rest`, so the term carries no FAULT (the S2-B checker's one
    # obstacle, PRICE-T-TRUST ADDENDUM 2) and copies no continuation; the unwritten read still faults, by the load at -1.
    def has_fault(t):
        if t == FAULT:
            return True
        return isinstance(t, (tuple, list)) and any(has_fault(u) for u in t)
    try:
        r = interp(translate(un, poison_join=True)[0], {'n': 3}, {'H': {}, 'R': {}})
        expect(r[0] == 'stuck' and 'index fault' in r[1], 'A25 poison_join must fault on the unwritten read by its load: %r' % (r[:2],))
        pj = translate(src, poison_join=True)[0]
        for n_, want in ((5, 15), (99, sum(range(1, 17))), (0, 0), (-3, 0)):
            r = interp(pj, {'src': ('cap', 0), 'n': n_}, stp)
            expect(r[0] == 'done' and r[1] == ('int', want), 'A25 poison_join green n=%d: %r' % (n_, r[:2]))
        r = interp(translate(open(os.path.join(obj, 'plant_R1.O0.ll')).read(), poison_join=True)[0], {'src': ('cap', 0), 'n': 16}, stp)
        expect(r[0] == 'stuck' and 'index fault' in r[1], 'A25 poison_join plant_R1 n=16 must still fault: %r' % (r,))
        import glob
        left, ctl = [], []
        for f in sorted(glob.glob(os.path.join(here, '..', 'object*', '*.ll'))):
            ll = open(f).read()
            try:
                pp = translate(ll, layer=True, nodefault=True, poison=True)
            except Reject:
                continue
            if has_fault(pp[0]) or has_fault(pp[2]):
                ctl.append(os.path.basename(f))
            pq = translate(ll, layer=True, nodefault=True, poison_join=True)
            if has_fault(pq[0]) or has_fault(pq[2]):
                left.append(os.path.basename(f))
        expect(ctl, 'A25 control: some plain-poison chain term must carry FAULT, or the check below cannot fail')
        expect(not left, 'A25 FAULT left in poison_join chain terms: %r' % (left,))
    except Exception as e:
        expect(False, 'A25 raised %r' % (e,))
    # A26 (row 737, PREDICTIONS-T-MOVEFORM MF1-MF2): movechk_formed probes a pointer FORMED in registers (a gep result) where it
    # escapes unchecked: a ptrtoint, a `ret ptr`, a null compare. Over probes/movechk_formed, every mode, both movechk forms, each
    # fixture's formed offset read from its C source: a fixture refused without the flag is refused with it; one that faults
    # without it faults the same way; one accepted whose formed offset leaves [0, 16] (C's rule) FAULTS at its probe (offset - 1);
    # every other outcome is unchanged. The set of fixtures that newly fault is the measured residue (logs/t-moveform-before.out).
    try:
        pf = os.path.join(here, '..', 'probes', 'movechk_formed')
        newly = set()
        for f in sorted(os.listdir(pf)):
            if not f.endswith('.O0.ll'):
                continue
            nm = f[:-6]
            ll = open(os.path.join(pf, f)).read()
            sg, k_ = re.findall(r'p ([+-]) (\d+)', open(os.path.join(pf, nm + '.c')).read())[0]
            o_ = int(k_) if sg == '+' else -int(k_)
            for mode in itertools.product((False, True), repeat=3):
                for mj in (False, True):
                    def run26(**k):
                        try:
                            return interp(translate(ll, *mode, movechk=True, movechk_join=mj, **k)[0], {'p': ('cap', 0)},
                                          {'H': dict(Hs), 'R': {0: 16}})[:2]
                        except Reject as e:
                            return ('REJ', str(e))
                    off, on = run26(), run26(movechk_formed=True)
                    if off[0] in ('REJ', 'stuck') or 0 <= o_ <= 16:
                        expect(on == off, 'A26 %s %r mj=%s: the flag must not change %r, got %r' % (nm, mode, mj, off, on))
                    else:
                        newly.add(nm)
                        expect(on[0] == 'stuck' and 'load index fault p=0 i=%d' % (o_ - 1) in on[1],
                               'A26 %s %r mj=%s must fault at %d: %r' % (nm, mode, mj, o_ - 1, on))
        expect(newly == {'mc_fdiff', 'mc_fret', 'mc_fnull'}, 'A26 the residue fixtures: %r' % (sorted(newly),))
    except Exception as e:
        expect(False, 'A26 raised %r' % (e,))
    # A27 (row 786, PRICE-CARES-WHOLE route H): under heapcap, a `malloc` result (here in the entry block; A27b: any block on no
    # cycle) is a region whose cap the caller
    # provides (ARG_<name>, as framecap's array); `free` of it emits nothing; its null test folds as C2's (assumed_nonnull). The
    # plants are clang -O0 output (CMD.txt's flags without -g) of hc.c and hi.c, embedded verbatim: hc mallocs 4 bytes, writes
    # and reads buf[2], frees, returns buf[2] + n; hi frees an INTERIOR pointer (buf + 1), which must be refused.
    try:
        hc27 = 'define i32 @hc(i32 noundef %n) #0 {\nentry:\n  %retval = alloca i32, align 4\n  %n.addr = alloca i32, align 4\n  %buf = alloca ptr, align 8\n  %r = alloca i32, align 4\n  store i32 %n, ptr %n.addr, align 4\n  %call = call ptr @malloc(i64 noundef 4) #3\n  store ptr %call, ptr %buf, align 8\n  %0 = load ptr, ptr %buf, align 8\n  %tobool = icmp ne ptr %0, null\n  br i1 %tobool, label %if.end, label %if.then\n\nif.then:                                          ; preds = %entry\n  store i32 -1, ptr %retval, align 4\n  br label %return\n\nif.end:                                           ; preds = %entry\n  %1 = load ptr, ptr %buf, align 8\n  %arrayidx = getelementptr inbounds i8, ptr %1, i64 2\n  store i8 7, ptr %arrayidx, align 1\n  %2 = load ptr, ptr %buf, align 8\n  %arrayidx1 = getelementptr inbounds i8, ptr %2, i64 2\n  %3 = load i8, ptr %arrayidx1, align 1\n  %conv = zext i8 %3 to i32\n  %4 = load i32, ptr %n.addr, align 4\n  %add = add nsw i32 %conv, %4\n  store i32 %add, ptr %r, align 4\n  %5 = load ptr, ptr %buf, align 8\n  call void @free(ptr noundef %5)\n  %6 = load i32, ptr %r, align 4\n  store i32 %6, ptr %retval, align 4\n  br label %return\n\nreturn:                                           ; preds = %if.end, %if.then\n  %7 = load i32, ptr %retval, align 4\n  ret i32 %7\n}\n'
        hi27 = 'define i32 @hi(i32 noundef %n) #0 {\nentry:\n  %n.addr = alloca i32, align 4\n  %buf = alloca ptr, align 8\n  store i32 %n, ptr %n.addr, align 4\n  %call = call ptr @malloc(i64 noundef 4) #3\n  store ptr %call, ptr %buf, align 8\n  %0 = load ptr, ptr %buf, align 8\n  %arrayidx = getelementptr inbounds i8, ptr %0, i64 1\n  store i8 7, ptr %arrayidx, align 1\n  %1 = load ptr, ptr %buf, align 8\n  %add.ptr = getelementptr inbounds i8, ptr %1, i64 1\n  call void @free(ptr noundef %add.ptr)\n  %2 = load i32, ptr %n.addr, align 4\n  ret i32 %2\n}\n'
        try:
            translate(hc27, layer=True, nodefault=True, capvar=True)
            expect(False, 'A27 without heapcap, hc must be rejected at the malloc')
        except Reject as e:
            expect('not a region base' in str(e), 'A27 without heapcap, the old reason: %s' % (e,))
        for kw27 in ({}, {'layer': True, 'capvar': True}, {'layer': True, 'nodefault': True, 'capvar': True}):
            ph27, ih27, _ = translate(hc27, heapcap=True, **kw27)
            n27 = {'alloc': 0, 'free': 0}

            def walk27(o):
                if isinstance(o, tuple):
                    if len(o) == 5 and o[0] == 'letOp' and o[1] in n27:
                        n27[o[1]] += 1
                    for x in o:
                        walk27(x)
                elif isinstance(o, list):
                    for x in o:
                        walk27(x)
            walk27(ph27)
            expect(n27 == {'alloc': 0, 'free': 0}, 'A27 %r heapcap alloc/free letOps: %r' % (kw27, n27))
            expect(ih27.get('heapcap') == [['call', '4']], 'A27 %r heapcap info: %r' % (kw27, ih27.get('heapcap')))
            expect(any(a.startswith('%0 ') for a in ih27.get('assumed_nonnull', [])),
                   'A27 %r the null test folds (C2): %r' % (kw27, ih27.get('assumed_nonnull')))
            for n_ in (0, 5, 100):
                r27 = interp(ph27, {'n': n_, 'call': ('cap', 100)}, {'H': {100 + j: 171 for j in range(4)}, 'R': {100: 4}})
                v27 = r27[1][-1] if r27[0] == 'done' and isinstance(r27[1], tuple) else None
                expect(v27 == 7 + n_, 'A27 %r n=%d returns buf[2] + n = %d: %r' % (kw27, n_, 7 + n_, r27[:2]))
            r27 = interp(ph27, {'n': 1, 'call': ('cap', 100)}, {'H': {100: 171, 101: 171}, 'R': {100: 2}})
            expect(r27[0] == 'stuck' and 'store index fault' in r27[1],
                   'A27 %r a 2-cell region (smaller than the malloc asked) faults at the store: %r' % (kw27, r27[:2]))
        try:
            translate(hi27, heapcap=True)
            expect(False, 'A27 hi (free of buf + 1) must be rejected')
        except Reject as e:
            expect('interior pointer' in str(e), 'A27 hi, the reason: %s' % (e,))
    except Exception as e:
        expect(False, 'A27 raised %r' % (e,))
    # A28 (row 787, PRICE-CARES-WHOLE G5, B-narrow): under outtag, a `store ptr` of null or of a heap-cap base (offset 0) through
    # a pointer PARAMETER writes an int TAG into that parameter's cell (0 null, 1 + the heap region's index), so an out-parameter
    # like c-ares' `*bufp` is in the term; any other pointer written through a parameter is refused. Plants: clang -O0 output of
    # ot.c (`*bufp = NULL`; malloc; on n > 0 free and return 2; else `*bufp = buf`, return 0) and ob.c (`*bufp = p`, a parameter).
    try:
        ot28 = 'define i32 @ot(i32 noundef %n, ptr noundef %bufp) #0 {\nentry:\n  %retval = alloca i32, align 4\n  %n.addr = alloca i32, align 4\n  %bufp.addr = alloca ptr, align 8\n  %buf = alloca ptr, align 8\n  store i32 %n, ptr %n.addr, align 4\n  store ptr %bufp, ptr %bufp.addr, align 8\n  %0 = load ptr, ptr %bufp.addr, align 8\n  store ptr null, ptr %0, align 8\n  %call = call ptr @malloc(i64 noundef 4) #3\n  store ptr %call, ptr %buf, align 8\n  %1 = load ptr, ptr %buf, align 8\n  %tobool = icmp ne ptr %1, null\n  br i1 %tobool, label %if.end, label %if.then\n\nif.then:                                          ; preds = %entry\n  store i32 1, ptr %retval, align 4\n  br label %return\n\nif.end:                                           ; preds = %entry\n  %2 = load ptr, ptr %buf, align 8\n  %arrayidx = getelementptr inbounds i8, ptr %2, i64 0\n  store i8 9, ptr %arrayidx, align 1\n  %3 = load i32, ptr %n.addr, align 4\n  %cmp = icmp sgt i32 %3, 0\n  br i1 %cmp, label %if.then1, label %if.end2\n\nif.then1:                                         ; preds = %if.end\n  %4 = load ptr, ptr %buf, align 8\n  call void @free(ptr noundef %4)\n  store i32 2, ptr %retval, align 4\n  br label %return\n\nif.end2:                                          ; preds = %if.end\n  %5 = load ptr, ptr %buf, align 8\n  %6 = load ptr, ptr %bufp.addr, align 8\n  store ptr %5, ptr %6, align 8\n  store i32 0, ptr %retval, align 4\n  br label %return\n\nreturn:                                           ; preds = %if.end2, %if.then1, %if.then\n  %7 = load i32, ptr %retval, align 4\n  ret i32 %7\n}\n'
        ob28 = 'define i32 @ob(ptr noundef %bufp, ptr noundef %p) #0 {\nentry:\n  %bufp.addr = alloca ptr, align 8\n  %p.addr = alloca ptr, align 8\n  store ptr %bufp, ptr %bufp.addr, align 8\n  store ptr %p, ptr %p.addr, align 8\n  %0 = load ptr, ptr %p.addr, align 8\n  %1 = load ptr, ptr %bufp.addr, align 8\n  store ptr %0, ptr %1, align 8\n  ret i32 0\n}\n'
        try:
            translate(ot28, heapcap=True)
            expect(False, 'A28 without outtag, ot must be rejected at *bufp = NULL')
        except Reject as e:
            expect('null' in str(e), 'A28 without outtag, the old reason: %s' % (e,))
        for kw28 in ({}, {'layer': True, 'capvar': True}, {'layer': True, 'nodefault': True, 'capvar': True}):
            pt28, it28, _ = translate(ot28, heapcap=True, outtag=True, **kw28)
            expect(it28.get('outtag') == ['bufp'], 'A28 %r outtag info: %r' % (kw28, it28.get('outtag')))
            for n_, want_ret, want_tag in ((0, 0, 1), (5, 2, 0)):
                r28 = interp(pt28, {'n': n_, 'bufp': ('cap', 200), 'call': ('cap', 100)},
                             {'H': {200: 77, 100: 171, 101: 171, 102: 171, 103: 171}, 'R': {200: 1, 100: 4}})
                v28 = r28[1][-1] if r28[0] == 'done' and isinstance(r28[1], tuple) else None
                tag28 = r28[3]['H'].get(200) if r28[0] == 'done' else None
                expect(v28 == want_ret and tag28 == want_tag,
                       'A28 %r n=%d returns %d with *bufp tag %d: %r tag %r' % (kw28, n_, want_ret, want_tag, r28[:2], tag28))
        try:
            translate(ob28, heapcap=True, outtag=True)
            expect(False, 'A28 ob (a parameter written through *bufp) must be rejected')
        except Reject as e:
            expect('out-tag' in str(e), 'A28 ob, the reason: %s' % (e,))
    except Exception as e:
        expect(False, 'A28 raised %r' % (e,))
    # A27b (row 785's finding, the W4 twin of ares_create_query): heapcap needs a malloc that runs AT MOST ONCE, not one in the
    # entry block: a malloc after a loop (hl.c, in for.end) is a heap region; a malloc INSIDE a loop (hk.c, in for.body) would
    # get the same caller region at every call, so it is refused. Plants: clang -O0 output of hl.c and hk.c, embedded verbatim.
    try:
        hl27 = 'define i32 @hl(i32 noundef %n) #0 {\nentry:\n  %retval = alloca i32, align 4\n  %n.addr = alloca i32, align 4\n  %s = alloca i32, align 4\n  %i = alloca i32, align 4\n  %buf = alloca ptr, align 8\n  store i32 %n, ptr %n.addr, align 4\n  store i32 0, ptr %s, align 4\n  store i32 0, ptr %i, align 4\n  br label %for.cond\n\nfor.cond:                                         ; preds = %for.inc, %entry\n  %0 = load i32, ptr %i, align 4\n  %1 = load i32, ptr %n.addr, align 4\n  %cmp = icmp slt i32 %0, %1\n  br i1 %cmp, label %for.body, label %for.end\n\nfor.body:                                         ; preds = %for.cond\n  %2 = load i32, ptr %s, align 4\n  %add = add nsw i32 %2, 1\n  store i32 %add, ptr %s, align 4\n  br label %for.inc\n\nfor.inc:                                          ; preds = %for.body\n  %3 = load i32, ptr %i, align 4\n  %inc = add nsw i32 %3, 1\n  store i32 %inc, ptr %i, align 4\n  br label %for.cond, !llvm.loop !6\n\nfor.end:                                          ; preds = %for.cond\n  %call = call ptr @malloc(i64 noundef 4) #3\n  store ptr %call, ptr %buf, align 8\n  %4 = load ptr, ptr %buf, align 8\n  %tobool = icmp ne ptr %4, null\n  br i1 %tobool, label %if.end, label %if.then\n\nif.then:                                          ; preds = %for.end\n  store i32 0, ptr %retval, align 4\n  br label %return\n\nif.end:                                           ; preds = %for.end\n  %5 = load ptr, ptr %buf, align 8\n  %arrayidx = getelementptr inbounds i8, ptr %5, i64 1\n  store i8 3, ptr %arrayidx, align 1\n  %6 = load i32, ptr %s, align 4\n  %7 = load ptr, ptr %buf, align 8\n  %arrayidx1 = getelementptr inbounds i8, ptr %7, i64 1\n  %8 = load i8, ptr %arrayidx1, align 1\n  %conv = zext i8 %8 to i32\n  %add2 = add nsw i32 %6, %conv\n  store i32 %add2, ptr %s, align 4\n  %9 = load ptr, ptr %buf, align 8\n  call void @free(ptr noundef %9)\n  %10 = load i32, ptr %s, align 4\n  store i32 %10, ptr %retval, align 4\n  br label %return\n\nreturn:                                           ; preds = %if.end, %if.then\n  %11 = load i32, ptr %retval, align 4\n  ret i32 %11\n}\n'
        hk27 = 'define i32 @hk(i32 noundef %n) #0 {\nentry:\n  %retval = alloca i32, align 4\n  %n.addr = alloca i32, align 4\n  %i = alloca i32, align 4\n  %buf = alloca ptr, align 8\n  store i32 %n, ptr %n.addr, align 4\n  store i32 0, ptr %i, align 4\n  br label %for.cond\n\nfor.cond:                                         ; preds = %for.inc, %entry\n  %0 = load i32, ptr %i, align 4\n  %1 = load i32, ptr %n.addr, align 4\n  %cmp = icmp slt i32 %0, %1\n  br i1 %cmp, label %for.body, label %for.end\n\nfor.body:                                         ; preds = %for.cond\n  %call = call ptr @malloc(i64 noundef 4) #3\n  store ptr %call, ptr %buf, align 8\n  %2 = load ptr, ptr %buf, align 8\n  %tobool = icmp ne ptr %2, null\n  br i1 %tobool, label %if.end, label %if.then\n\nif.then:                                          ; preds = %for.body\n  store i32 0, ptr %retval, align 4\n  br label %return\n\nif.end:                                           ; preds = %for.body\n  %3 = load ptr, ptr %buf, align 8\n  %arrayidx = getelementptr inbounds i8, ptr %3, i64 0\n  store i8 1, ptr %arrayidx, align 1\n  %4 = load ptr, ptr %buf, align 8\n  call void @free(ptr noundef %4)\n  br label %for.inc\n\nfor.inc:                                          ; preds = %if.end\n  %5 = load i32, ptr %i, align 4\n  %inc = add nsw i32 %5, 1\n  store i32 %inc, ptr %i, align 4\n  br label %for.cond, !llvm.loop !6\n\nfor.end:                                          ; preds = %for.cond\n  %6 = load i32, ptr %n.addr, align 4\n  store i32 %6, ptr %retval, align 4\n  br label %return\n\nreturn:                                           ; preds = %for.end, %if.then\n  %7 = load i32, ptr %retval, align 4\n  ret i32 %7\n}\n'
        for kw27 in ({}, {'layer': True, 'capvar': True}, {'layer': True, 'nodefault': True, 'capvar': True}):
            pl27, il27, _ = translate(hl27, heapcap=True, **kw27)
            expect(il27.get('heapcap') == [['call', '4']], 'A27b %r hl heapcap info: %r' % (kw27, il27.get('heapcap')))
            for n_ in (0, 3):
                r27 = interp(pl27, {'n': n_, 'call': ('cap', 100)}, {'H': {100: 171, 101: 171, 102: 171, 103: 171}, 'R': {100: 4}})
                v27 = r27[1][-1] if r27[0] == 'done' and isinstance(r27[1], tuple) else None
                expect(v27 == n_ + 3, 'A27b %r hl n=%d returns n + 3: %r' % (kw27, n_, r27[:2]))
        try:
            translate(hk27, heapcap=True)
            expect(False, 'A27b hk (a malloc inside a loop) must be rejected')
        except Reject as e:
            expect('cycle' in str(e), 'A27b hk, the reason: %s' % (e,))
    except Exception as e:
        expect(False, 'A27b raised %r' % (e,))
    # A29 (row 785 part 2, the whole of ares_create_query: `max_udp_size ? EDNSFIXEDSZ : 0`): an integer `select` is
    # `letE (ite c (ret a) (ret b)) x rest`, row 558's joined form: ONE copy of the rest, never one per arm. Plant: clang -O0
    # output of sl.c (`k = n + (c ? 11 : 0)`), embedded verbatim.
    try:
        sl29 = 'define i32 @sl(i32 noundef %c, i32 noundef %n) #0 {\nentry:\n  %c.addr = alloca i32, align 4\n  %n.addr = alloca i32, align 4\n  %k = alloca i32, align 4\n  store i32 %c, ptr %c.addr, align 4\n  store i32 %n, ptr %n.addr, align 4\n  %0 = load i32, ptr %n.addr, align 4\n  %1 = load i32, ptr %c.addr, align 4\n  %tobool = icmp ne i32 %1, 0\n  %2 = zext i1 %tobool to i64\n  %cond = select i1 %tobool, i32 11, i32 0\n  %add = add nsw i32 %0, %cond\n  store i32 %add, ptr %k, align 4\n  %3 = load i32, ptr %k, align 4\n  ret i32 %3\n}\n'
        for kw29 in ({}, {'layer': True, 'capvar': True}, {'layer': True, 'nodefault': True, 'capvar': True}):
            ps29 = translate(sl29, **kw29)[0]
            nl29 = [0]

            def walk29(o):
                if isinstance(o, tuple):
                    if len(o) == 4 and o[0] == 'letE' and o[2] == 'cond':   # the select's own letE, by its bound name (a
                        nl29[0] += 1                                        # `zext i1` makes one of the same shape: `%2`)
                    for x in o:
                        walk29(x)
                elif isinstance(o, list):
                    for x in o:
                        walk29(x)
            walk29(ps29)
            expect(nl29[0] == 1, 'A29 %r one letE for the one select: %r' % (kw29, nl29[0]))
            for c_ in (0, 1, 7):
                for n_ in (0, 5):
                    r29 = interp(ps29, {'c': c_, 'n': n_}, {'H': {}, 'R': {}})
                    v29 = r29[1][-1] if r29[0] == 'done' and isinstance(r29[1], tuple) else None
                    expect(v29 == n_ + (11 if c_ else 0), 'A29 %r c=%d n=%d: %r' % (kw29, c_, n_, r29[:2]))
    except Exception as e:
        expect(False, 'A29 raised %r' % (e,))
    # A30 (row 788, the whole of ares_create_query: `DNS__SET16BIT((h) + 4, v)`): under gepchain a GEP of a GEP composes its
    # offsets, and the INTERMEDIATE pointer is probed at (cap, o1 - 1) when o1 != 0 (row 737's probe), so an intermediate outside
    # [0, R] faults (C's one-past-the-end rule) even when the final index brings the access back in range: the reason refuter
    # probe A6 refuses the fold without the flag. Plant: clang -O0 output of gc.c (`(h + k)[j] = 7; return h[4];`), verbatim.
    try:
        gc30 = 'define i32 @gc(ptr noundef %h, i32 noundef %k, i32 noundef %j) #0 {\nentry:\n  %h.addr = alloca ptr, align 8\n  %k.addr = alloca i32, align 4\n  %j.addr = alloca i32, align 4\n  store ptr %h, ptr %h.addr, align 8\n  store i32 %k, ptr %k.addr, align 4\n  store i32 %j, ptr %j.addr, align 4\n  %0 = load ptr, ptr %h.addr, align 8\n  %1 = load i32, ptr %k.addr, align 4\n  %idx.ext = sext i32 %1 to i64\n  %add.ptr = getelementptr inbounds i8, ptr %0, i64 %idx.ext\n  %2 = load i32, ptr %j.addr, align 4\n  %idxprom = sext i32 %2 to i64\n  %arrayidx = getelementptr inbounds i8, ptr %add.ptr, i64 %idxprom\n  store i8 7, ptr %arrayidx, align 1\n  %3 = load ptr, ptr %h.addr, align 8\n  %arrayidx1 = getelementptr inbounds i8, ptr %3, i64 4\n  %4 = load i8, ptr %arrayidx1, align 1\n  %conv = zext i8 %4 to i32\n  ret i32 %conv\n}\n'
        try:
            translate(gc30, layer=True, capvar=True)
            expect(False, 'A30 without gepchain, gc must be rejected (A6)')
        except Reject as e:
            expect('GEP of a GEP' in str(e), 'A30 without gepchain, the old reason: %s' % (e,))
        for kw30 in ({}, {'layer': True, 'capvar': True}, {'layer': True, 'nodefault': True, 'capvar': True}):
            pg30, ig30, _ = translate(gc30, gepchain=True, **kw30)
            expect(ig30.get('gepchain') == ['arrayidx'], 'A30 %r gepchain info: %r' % (kw30, ig30.get('gepchain')))
            for k_, j_, ok_ in ((4, 0, True), (8, -4, True), (0, 4, True), (100, -96, False), (9, -5, False), (-1, 5, False)):
                r30 = interp(pg30, {'h': ('cap', 0), 'k': k_, 'j': j_}, {'H': {c: 0 for c in range(8)}, 'R': {0: 8}})
                v30 = r30[1][-1] if r30[0] == 'done' and isinstance(r30[1], tuple) else None
                if ok_:
                    expect(v30 == 7, 'A30 %r k=%d j=%d (intermediate in [0, 8]) returns 7: %r' % (kw30, k_, j_, r30[:2]))
                else:
                    expect(r30[0] == 'stuck' and 'load index fault' in r30[1],
                           'A30 %r k=%d j=%d (intermediate outside [0, 8]) faults at the probe: %r' % (kw30, k_, j_, r30[:2]))
    except Exception as e:
        expect(False, 'A30 raised %r' % (e,))
    # A31 (row 816, PREDICTIONS-T-INTAG): under intag K, a pointer LOADED FROM DATA is an Int TAG (0 NULL, j for the caller's
    # string region s_j); a dereference dispatches K ways, and tag 0 or a tag past K faults by a load at -1. Fixtures
    # probes/intag/it_walk.c (sudo's copy-loop shape: `from = *av` stored before its NULL test, `from++`, `av++`) and it_index.c
    # (`av[0][k]`). The expected column is the ASan -O0 binary's (probes/intag/it.native.txt, written by run_native.py), never
    # typed here: a number is the native result, `ASAN:*` must fault in T, and a T-ONLY row (a tag past K) must fault.
    try:
        pi31 = os.path.join(here, '..', 'probes', 'intag')
        src31 = {fn: open(os.path.join(pi31, 'it_%s.O0.ll' % fn)).read() for fn in ('walk', 'index')}
        for fn, old_ in (('walk', 'not a region base'), ('index', 'gep form')):
            try:
                translate(src31[fn], layer=True, capvar=True)
                expect(False, 'A31 without intag, it_%s must be rejected' % fn)
            except Reject as e:
                expect(old_ in str(e), 'A31 without intag, it_%s the old reason: %s' % (fn, e))
        rows31 = [l.split() for l in open(os.path.join(pi31, 'it.native.txt')).read().splitlines() if l.strip()]
        expect(len(rows31) == 19 and all(len(r_) == 7 and r_[5] == '->' for r_ in rows31), 'A31 native table: %d rows' % len(rows31))

        def num31(v):
            return _sx(v[2], v[1]) if v[0] == 'bits' else v[1]
        chain31 = {'layer': True, 'nodefault': True, 'capvar': True}
        for kw31 in ({}, {'layer': True, 'capvar': True}, chain31,
                     dict(chain31, movechk_join=True, poison_join=True, movechk_formed=True)):
            pg31 = {}
            for fn in ('walk', 'index'):
                p31, i31, _ = translate(src31[fn], intag=2, **kw31)
                pg31[fn] = p31
                want_ = {'k': 2, 'slots': ['from'] if fn == 'walk' else [], 'cells': ['av']}
                expect(i31.get('intag') == want_, 'A31 %r it_%s intag info: %r' % (kw31, fn, i31.get('intag')))
                lt31 = lean_file(p31, i31, 'it_' + fn)
                expect('IN-TAG' in lt31, 'A31 %r it_%s: the Lean header names IN-TAG' % (kw31, fn))
                if kw31.get('capvar'):
                    expect('CAP_s1' in lt31 and 'CAP_s2' in lt31, 'A31 %r it_%s: Γ₀ holds CAP_s1, CAP_s2' % (kw31, fn))
                if kw31.get('nodefault'):
                    expect(repr(FAULT) not in repr(p31), 'A31 %r it_%s: the chain term has no FAULT' % (kw31, fn))
            for fn, k_, s1_, s2_, av_, _arrow, want in rows31:
                b1, b2, tg = [int(x, 16) for x in s1_.split(',')], [int(x, 16) for x in s2_.split(',')], [int(t) for t in av_.split(',')]
                H31 = dict([(j, t) for j, t in enumerate(tg)] + [(100 + j, b) for j, b in enumerate(b1)] +
                           [(200 + j, b) for j, b in enumerate(b2)])
                r31 = interp(pg31[fn], {'av': ('cap', 0), 's1': ('cap', 100), 's2': ('cap', 200), 'k': int(k_)},
                             {'H': H31, 'R': {0: len(tg), 100: len(b1), 200: len(b2)}})
                if re.fullmatch(r'-?\d+', want):
                    expect(r31[0] == 'done' and num31(r31[1]) == int(want),
                           'A31 %r %s k=%s s1=%s s2=%s av=%s returns native %s: %r' % (kw31, fn, k_, s1_, s2_, av_, want, r31[:2]))
                else:
                    expect(r31[0] == 'stuck' and 'load index fault' in r31[1],
                           'A31 %r %s k=%s s1=%s s2=%s av=%s faults (%s): %r' % (kw31, fn, k_, s1_, s2_, av_, want, r31[:2]))
    except Exception as e:
        expect(False, 'A31 raised %r' % (e,))
    # A32 (row 817, PREDICTIONS-T-RETHEAP): under retheap, G7 takes a returned pointer into a HEAP-CAP region, `pair (bool true)
    # o` (NULL `pair (bool false) 0`), and refuses a function that frees (heapcap drops free: a dangling return would be unseen).
    # Fixtures probes/retheap/rh.c (NULL, or b + k for b = malloc(n), b[i] = i + 10) and rh_free.c (a dangling return). The
    # expected column is the ASan -O0 binary's (rh.native.txt, written by run_native.py): NULL, BYTE v (the byte at the returned
    # pointer), END (one past the end). Never typed here.
    try:
        pr32 = os.path.join(here, '..', 'probes', 'retheap')
        rh32 = open(os.path.join(pr32, 'rh.O0.ll')).read()
        rf32 = open(os.path.join(pr32, 'rh_free.O0.ll')).read()
        for nm32, s32 in (('rh', rh32), ('rh_free', rf32)):
            try:
                translate(s32, heapcap=True, layer=True, capvar=True)
                expect(False, 'A32 without retheap, %s must be rejected' % nm32)
            except Reject as e:
                expect('a pointer used as a value' in str(e), 'A32 without retheap, %s the old reason: %s' % (nm32, e))
        rows32 = [l.split() for l in open(os.path.join(pr32, 'rh.native.txt')).read().splitlines() if l.strip()]
        expect(len(rows32) == 8 and all(r_[2] == '->' for r_ in rows32), 'A32 native table: %d rows' % len(rows32))
        chain32 = {'layer': True, 'nodefault': True, 'capvar': True}
        try:   # the default (non-layer) subset refuses rh's `(char)(i + 10)` (a trunc): mode {} is out of A32's reach, said here
            translate(rh32, heapcap=True, retheap=True)
            expect(False, 'A32 {} rh: the default subset must refuse its trunc')
        except Reject as e:
            expect('trunc i64' in str(e), 'A32 {} rh, the reason is the trunc: %s' % (e,))
        for kw32 in ({'layer': True, 'capvar': True}, chain32,
                     dict(chain32, movechk_join=True, poison_join=True, movechk_formed=True)):
            try:
                translate(rf32, heapcap=True, retheap=True, **kw32)
                expect(False, 'A32 %r rh_free must be refused under retheap' % (kw32,))
            except Reject as e:
                expect('free' in str(e), 'A32 %r rh_free, the reason names free: %s' % (kw32, e))
            p32, i32, _ = translate(rh32, heapcap=True, retheap=True, **kw32)
            expect(i32.get('ret_region') == 'call', 'A32 %r ret_region: %r' % (kw32, i32.get('ret_region')))
            expect('RET-HEAP' in lean_file(p32, i32, 'rh'), 'A32 %r the Lean header names RET-HEAP' % (kw32,))
            for r_ in rows32:
                n_, k_, want = int(r_[0]), int(r_[1]), ' '.join(r_[3:])
                r32 = interp(p32, {'n': n_, 'k': k_, 'call': ('cap', 100)},
                             {'H': {100 + j: 171 for j in range(max(n_, 0))}, 'R': {100: max(n_, 0)}})
                ok_ = r32[0] == 'done' and r32[1][0] == 'pair'
                if want == 'NULL':
                    ok_ = ok_ and r32[1] == ('pair', ('bool', False), ('int', 0))
                elif want == 'END':
                    ok_ = ok_ and r32[1] == ('pair', ('bool', True), ('int', n_))
                else:
                    o_ = r32[1][2][1] if ok_ and r32[1][1] == ('bool', True) and r32[1][2][0] == 'int' else None
                    ok_ = o_ is not None and r32[3]['H'].get(100 + o_) == int(want.split()[1])
                expect(ok_, 'A32 %r rh n=%d k=%d returns native %s: %r' % (kw32, n_, k_, want, r32[:2]))
    except Exception as e:
        expect(False, 'A32 raised %r' % (e,))
    # A33-A35 (row 836, PREDICTIONS-T-DNRULES): T's three rules for musl __dn_expand, one fixture each in probes/dnrules/. The
    # expected column is the ASan + signed-overflow UBSan -O0 binary's (dnrules.native.txt, written by run_native.py): `RET r`.
    # Never typed here. Each arm runs in {}, {layer}, {layer, nodefault, capvar} and the last with the hardened three.
    dr = os.path.join(here, '..', 'probes', 'dnrules')
    try:
        rows_dr = [l.split() for l in open(os.path.join(dr, 'dnrules.native.txt')).read().splitlines() if l.strip()]
        expect(len(rows_dr) == 31 and all(r_[-3:-1] == ['->', 'RET'] for r_ in rows_dr), 'A33-A35 native table: %d rows' % len(rows_dr))
    except Exception as e:
        rows_dr = []
        expect(False, 'A33-A35 native table raised %r' % (e,))
    modes_dr = ({}, {'layer': True}, {'layer': True, 'nodefault': True, 'capvar': True},
                {'layer': True, 'nodefault': True, 'capvar': True, 'movechk_join': True, 'poison_join': True, 'movechk_formed': True})

    def ret_dr(r, kw):   # the term's return as an Int (layer mode returns `bits 32`, read signed)
        if r[0] != 'done':
            return None
        if kw.get('layer'):
            return _sx(r[1][2], 32) if r[1][0] == 'bits' and r[1][1] == 32 else None
        return r[1][1] if r[1][0] == 'int' else None

    def mem_dr(r_):   # (L, N, K, store) of an or1/pe row: the block of L bytes at 100
        bs = [int(h, 16) for h in r_[4].split(',')]
        return int(r_[1]), int(r_[2]), int(r_[3]), {'H': {100 + j: b for j, b in enumerate(bs)}, 'R': {100: int(r_[1])}}
    # A33 (B1): under oneregion 'base:end,src', end and src point INTO base's region: no cap of their own, each enters as (base's
    # cap, ARG_<P>), an Int offset in the state. or1: p = src, p = base + (c - 128), p + 1; without the flag p holds two regions.
    try:
        or1 = open(os.path.join(dr, 'or1.O0.ll')).read()
        try:
            translate(or1)
            expect(False, 'A33 without oneregion, or1 must be rejected')
        except Reject as e:
            expect('ptr slot p holds two regions' in str(e), 'A33 without oneregion, the old reason: %s' % (e,))
        for bad in ('base:end,nosuch', 'base:base,end', 'nosuch:end'):
            try:
                translate(or1, oneregion=bad)
                expect(False, 'A33 oneregion=%r must be refused' % (bad,))
            except Reject as e:
                expect('one-region' in str(e), 'A33 oneregion=%r, the reason names one-region: %s' % (bad, e))
        for kw in modes_dr:
            p33, i33, _ = translate(or1, oneregion='base:end,src', **kw)
            expect(i33.get('oneregion') == {'base': 'base', 'shared': ['end', 'src']}, 'A33 %r info: %r' % (kw, i33.get('oneregion')))
            expect(('cap', 'base') in i33['layout'] and ('cap', 'end') not in i33['layout'] and ('cap', 'src') not in i33['layout'],
                   'A33 %r layout: %r' % (kw, i33['layout']))
            expect('ONE-REGION' in lean_file(p33, i33, 'or1'), 'A33 %r the Lean header names ONE-REGION' % (kw,))
            for r_ in [r_ for r_ in rows_dr if r_[0] == 'or1']:
                L_, N_, K_, st_ = mem_dr(r_)
                r33 = interp(p33, {'base': ('cap', 100), 'end': N_, 'src': K_}, st_)
                expect(ret_dr(r33, kw) == int(r_[-1]), 'A33 %r or1 %s returns native %s: %r' % (kw, ' '.join(r_[1:5]), r_[-1], r33[:2]))
    except Exception as e:
        expect(False, 'A33 raised %r' % (e,))
    # A34 (B2): under ptreq, `icmp eq|ne ptr` of two pointers in ONE region is the equality of their offsets; across two regions
    # it is refused. pe: `p != e`, `p == b + k`; pe2: `a == b` over two pointer parameters.
    try:
        pe = open(os.path.join(dr, 'pe.O0.ll')).read()
        pe2 = open(os.path.join(dr, 'pe2.O0.ll')).read()
        for nm34, s34 in (('pe', pe), ('pe2', pe2)):
            try:
                translate(s34)
                expect(False, 'A34 without ptreq, %s must be rejected' % nm34)
            except Reject as e:
                expect('a pointer used as a value' in str(e), 'A34 without ptreq, %s the old reason: %s' % (nm34, e))
        for kw in modes_dr:
            try:
                translate(pe2, ptreq=True, **kw)
                expect(False, 'A34 %r pe2 must be refused under ptreq' % (kw,))
            except Reject as e:
                expect('two regions' in str(e), 'A34 %r pe2, the reason names two regions: %s' % (kw, e))
            p34, i34, _ = translate(pe, ptreq=True, **kw)
            for r_ in [r_ for r_ in rows_dr if r_[0] == 'pe']:
                L_, N_, K_, st_ = mem_dr(r_)
                r34 = interp(p34, {'b': ('cap', 100), 'n': N_, 'k': K_}, st_)
                expect(ret_dr(r34, kw) == int(r_[-1]), 'A34 %r pe %s returns native %s: %r' % (kw, ' '.join(r_[1:5]), r_[-1], r34[:2]))
    except Exception as e:
        expect(False, 'A34 raised %r' % (e,))
    # A35 (B3): under intphi, an iN phi is a state slot as row 516's i1 phi is, written by each incoming edge's jump. ip: three
    # i32 phis (a constant/loaded clamp, two computed values, one in a loop). POST-PIN (RESULTS-T-DNRULES DR4): ip's third phi
    # feeds an add of a's load made in the block BEFORE the ternary, an SSA value live across blocks (a fourth construct, musl
    # v1.1.2's own shape, row 837), so under intphi ip is refused THERE; the values are read on ip1.c (the loop's ternary stored
    # first; its own native table ip1.native.txt, by run_native_ip1.py).
    try:
        ip = open(os.path.join(dr, 'ip.O0.ll')).read()
        ip1 = open(os.path.join(dr, 'ip1.O0.ll')).read()
        rows35 = [l.split() for l in open(os.path.join(dr, 'ip1.native.txt')).read().splitlines() if l.strip()]
        expect(len(rows35) == 9 and all(r_[0] == 'ip1' and r_[3:5] == ['->', 'RET'] for r_ in rows35), 'A35 ip1 table: %d rows' % len(rows35))
        for nm35, s35 in (('ip', ip), ('ip1', ip1)):
            try:
                translate(s35)
                expect(False, 'A35 without intphi, %s must be rejected' % nm35)
            except Reject as e:
                expect('outside the first subset: %cond = phi i32' in str(e), 'A35 without intphi, %s the old reason: %s' % (nm35, e))
        for kw in modes_dr:
            try:
                translate(ip, intphi=True, **kw)
                expect(False, 'A35 %r ip under intphi must be refused at the live-across value (row 837)' % (kw,))
            except Reject as e:
                expect('use of %7 with no value in this block' in str(e), 'A35 %r ip under intphi, the reason: %s' % (kw, e))
            p35, i35, _ = translate(ip1, intphi=True, **kw)
            expect([n for k_, n in i35['layout'] if k_ == 'phi'] == ['cond', 'cond5', 'cond11'], 'A35 %r layout: %r' % (kw, i35['layout']))
            for r_ in rows35:
                r35 = interp(p35, {'s': int(r_[1]), 't': int(r_[2])}, {'H': {}, 'R': {}})
                expect(ret_dr(r35, kw) == int(r_[-1]), 'A35 %r ip1 %s %s returns native %s: %r' % (kw, r_[1], r_[2], r_[-1], r35[:2]))
    except Exception as e:
        expect(False, 'A35 raised %r' % (e,))
    # A36 (row 837, PREDICTIONS-T-LIVELOAD B4): under liveload, a LOAD from a promoted slot read in a later block is bound at that
    # block's entry to the slot's state value, when no store to the slot can intervene on a path that does not re-run the load.
    # ip.c's third phi adds a's load %7 (for.body) in cond.end10; its PINNED native rows are dnrules.native.txt's `ip` rows.
    # probes/liveload/ip_st.O0.ll is the refusal plant (mk_plant.py: one store to a in cond.true8, so %7 is stale on that path).
    try:
        ip = open(os.path.join(dr, 'ip.O0.ll')).read()
        st36 = open(os.path.join(here, '..', 'probes', 'liveload', 'ip_st.O0.ll')).read()
        rows36 = [r_ for r_ in rows_dr if r_[0] == 'ip']
        expect(len(rows36) == 9, 'A36 ip rows: %d' % len(rows36))
        for kw in modes_dr:
            try:
                translate(ip, intphi=True, **kw)
                expect(False, 'A36 %r ip without liveload must be rejected' % (kw,))
            except Reject as e:
                expect('use of %7 with no value in this block' in str(e), 'A36 %r ip without liveload, the old reason: %s' % (kw, e))
            try:
                translate(st36, intphi=True, liveload=True, **kw)
                expect(False, 'A36 %r ip_st must be refused under liveload' % (kw,))
            except Reject as e:
                expect('live-load' in str(e) and '%a' in str(e), 'A36 %r ip_st, the reason names live-load and %%a: %s' % (kw, e))
            p36, i36, _ = translate(ip, intphi=True, liveload=True, **kw)
            expect(i36.get('liveload') == [('7', 'a', 'cond.end10')], 'A36 %r liveload info: %r' % (kw, i36.get('liveload')))
            for r_ in rows36:
                r36 = interp(p36, {'s': int(r_[1]), 't': int(r_[2])}, {'H': {}, 'R': {}})
                expect(ret_dr(r36, kw) == int(r_[-1]), 'A36 %r ip %s %s returns native %s: %r' % (kw, r_[1], r_[2], r_[-1], r36[:2]))
        # POST-PIN (RESULTS-T-LIVELOAD LL6): ip's live value is an INT slot's, so the arm never produced B4's POINTER branch,
        # which musl v1.1.2 takes. lp.c: p moves to offset 1, then `*(p + clamp)` reads p's load %2 after the clamp's merge.
        lp36 = open(os.path.join(here, '..', 'probes', 'liveload', 'lp.O0.ll')).read()
        rowsl = [l.split() for l in open(os.path.join(here, '..', 'probes', 'liveload', 'lp.native.txt')).read().splitlines() if l.strip()]
        expect(len(rowsl) == 9 and all(r_[0] == 'lp' and r_[3:5] == ['->', 'RET'] for r_ in rowsl), 'A36 lp table: %d rows' % len(rowsl))
        for kw in modes_dr:
            try:
                translate(lp36, intphi=True, **kw)
                expect(False, 'A36 %r lp without liveload must be rejected' % (kw,))
            except Reject as e:
                expect('use of %2 with no value in this block' in str(e), 'A36 %r lp without liveload, the old reason: %s' % (kw, e))
            pl, il, _ = translate(lp36, intphi=True, liveload=True, **kw)
            expect(il.get('liveload') == [('2', 'p', 'cond.end')], 'A36 %r lp liveload info: %r' % (kw, il.get('liveload')))
            for r_ in rowsl:
                bs = [int(h, 16) for h in r_[1].split(',')]
                rl = interp(pl, {'b': ('cap', 100), 's': int(r_[2])}, {'H': {100 + j: b for j, b in enumerate(bs)}, 'R': {100: len(bs)}})
                expect(ret_dr(rl, kw) == int(r_[-1]), 'A36 %r lp %s %s returns native %s: %r' % (kw, r_[1], r_[2], r_[-1], rl[:2]))
    except Exception as e:
        expect(False, 'A36 raised %r' % (e,))
    # A37 (row 910, PREDICTIONS-T-VOIDNOT VN6-VN8): two opt-in rules for a C function's MECHANICAL refusals. voidret: `ret void` is
    # read as `ret i32 0` (DECLARED DEVIATION: the term returns 0, a value the C caller never sees). boolnot: outside layer mode,
    # `%x = xor i1 A, true` (a C `!` whose value is used) is L1's `not A` (in layer mode too since row 917, A38). Fixture
    # probes/voidnot/vn.c (cJSON_Minify's form: `!` an operand of `&&` in a loop test, a write pointer trailing a read pointer in
    # ONE caller region); its native rows vn.native.txt (121, ASan, run_native_vn.py).
    try:
        vn37 = open(os.path.join(here, '..', 'probes', 'voidnot', 'vn.O0.ll')).read()
        rows37 = [l.split() for l in open(os.path.join(here, '..', 'probes', 'voidnot', 'vn.native.txt')).read().splitlines()
                  if l.strip()]
        expect(len(rows37) == 121 and all(len(r_) == 5 and r_[0] == 'vn' and r_[2:4] == ['->', 'OK'] for r_ in rows37),
               'A37 vn table: %d rows' % len(rows37))
        for kw in modes_dr:
            lay = bool(kw.get('layer'))
            old37 = 'outside the first subset: ' + ('ret void' if lay else '%lnot = xor i1 %13, true')
            try:
                translate(vn37, **kw)
                expect(False, 'A37 %r vn without the flags must be rejected' % (kw,))
            except Reject as e:
                expect(str(e) == old37, 'A37 %r vn without the flags, the old reason: %s' % (kw, e))
            if lay:   # VN6: in layer mode voidret alone suffices (the xor is row 511's)
                translate(vn37, voidret=True, **kw)
            else:     # VN6: outside it, boolnot alone reaches the return
                try:
                    translate(vn37, boolnot=True, **kw)
                    expect(False, 'A37 %r vn with boolnot alone must be rejected' % (kw,))
                except Reject as e:
                    expect(str(e) == 'outside the first subset: ret void', 'A37 %r vn boolnot alone: %s' % (kw, e))
            p37, i37, _ = translate(vn37, voidret=True, boolnot=True, **kw)
            expect(i37.get('voidret') == 1 and i37.get('boolnot') == 1,   # row 917: 1 in layer mode too (was absent there)
                   'A37 %r vn info voidret=%r boolnot=%r' % (kw, i37.get('voidret'), i37.get('boolnot')))
            for r_ in rows37:   # VN7: the heap after the call, and the return 0, against native
                b37 = bytes.fromhex('' if r_[1] == '-' else r_[1])
                n37, exp37 = len(b37) + 1, bytes.fromhex(r_[4])
                h37 = {100 + j: c for j, c in enumerate(b37)}
                h37[100 + n37 - 1] = 0
                r37 = interp(p37, {'s': ('cap', 100)}, {'H': h37, 'R': {100: n37}})
                ok37 = (r37[0] == 'done' and ret_dr(r37, kw) == 0 and len(exp37) == n37
                        and all(r37[3]['H'].get(100 + j) == exp37[j] for j in range(n37)))
                expect(ok37, 'A37 %r vn %s returns native OK %s: %r' % (kw, r_[1], r_[4], r37[:2]))
    except Exception as e:
        expect(False, 'A37 raised %r' % (e,))
    # A38 (row 917, PREDICTIONS-T-BOOLNOT-LAYER BL4): under --bool-not, LAYER mode reads `%x = xor i1 A, true` as L1's `not A`
    # before row 511's bool_xor; any other i1 xor, and the flag absent, read as before. Fixture vn.O0.ll (A37's), in modes_dr's
    # layer modes; the expected prog is DERIVED from the flag-absent prog by the one rewrite (nx38), never typed.
    def nx38(t):
        """Every bool_xor(A, true) (row 511's reading of the form) replaced by `not A`: (the term, the number replaced)."""
        if isinstance(t, list):
            r_ = [nx38(u) for u in t]
            return [u for u, _ in r_], sum(k for _, k in r_)
        if isinstance(t, tuple):
            if len(t) == 3 and t[:2] == ('prim', 'or') and isinstance(t[2], list) and len(t[2]) == 2:
                l_, r_ = t[2]
                if (isinstance(l_, tuple) and isinstance(r_, tuple) and len(l_) == 3 and len(r_) == 3
                        and l_[:2] == ('prim', 'and') and r_[:2] == ('prim', 'and') and len(l_[2]) == 2 and len(r_[2]) == 2
                        and l_[2][1] == ('prim', 'not', [('bool', True)]) and r_[2][1] == ('bool', True)
                        and r_[2][0] == ('prim', 'not', [l_[2][0]])):
                    a_, k_ = nx38(l_[2][0])
                    return ('prim', 'not', [a_]), k_ + 1
            r_ = [nx38(u) for u in t]
            return tuple(u for u, _ in r_), sum(k for _, k in r_)
        return t, 0
    try:
        vn38 = open(os.path.join(here, '..', 'probes', 'voidnot', 'vn.O0.ll')).read()
        vf38 = vn38.replace('xor i1 %13, true', 'xor i1 %13, false')
        expect(vn38.count('xor i1 %13, true') == 1 and vf38.count('xor i1 %13, false') == 1, 'A38 fixture: one xor site')
        for kw in modes_dr:
            if not kw.get('layer'):
                continue
            pv, iv, tv = translate(vn38, voidret=True, **kw)   # the flag absent: row 511's bool_xor, one site
            rw, k38 = nx38(pv)
            expect(k38 == 1, 'A38 %r vn flag absent: bool_xor(A, true) sites %d, not 1' % (kw, k38))
            pb, ib, tb = translate(vn38, voidret=True, boolnot=True, **kw)
            expect(repr(pb) == repr(rw) and repr(tb) == repr(tv),
                   'A38 %r vn --bool-not: the prog is not the flag-absent prog with its site read as `not A`' % (kw,))
            expect(ib.get('boolnot') == 1 and 'boolnot' not in iv,
                   'A38 %r vn info boolnot=%r (flag absent %r)' % (kw, ib.get('boolnot'), iv.get('boolnot')))
            pf, if38, _ = translate(vf38, voidret=True, boolnot=True, **kw)
            pf0, _, _ = translate(vf38, voidret=True, **kw)
            expect(repr(pf) == repr(pf0) and 'boolnot' not in if38,
                   'A38 %r vn with `xor i1 %%13, false` under --bool-not: not read as before (boolnot=%r)' % (kw, if38.get('boolnot')))
    except Exception as e:
        expect(False, 'A38 raised %r' % (e,))
    print('llvm2s1 selftest: %d arms failed' % len(fails))
    for f in fails:
        print('  FAIL', f)
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
