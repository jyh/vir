#!/usr/bin/env python3
"""STATUS-vir row 1017, step 1 (EXEC-CLAIMS): a model of StepsCheckK's checker `chkK` over the printer log of sudo's compiled fixed
unescape loop (probes/steps2/UnescPaths.lean, logs/bf-1270.log; UnescPathsB.lean, logs/bf-1271.log: the same program at other
constants). From the log it derives a claim for every label of the dispatcher (one measure d, rx = 0), re-checks every printed path
against those claims, reads the start as `startL` does, and runs five controls. Nothing is typed from the code: words, prices, tests,
loads, stores, calls, rd and every a come from the log. PRICE-STEPS-UNESC.md's rd is read from that page and compared, never used.
No Lean is run.

The model, each rule named by the Lean definition it copies (file:line at the tree this script was written against):
  AVL values      StepsCheckL.lean:52-58 (top, con w, lin c = x + c, rng n a b, idx c, len); a loaded cell is `.top` (chkK's load
                  pushes `.top`, StepsCheckK.lean:71; chkLet's, :42).
  AOps            `arithL` StepsCheckL.lean:76-81: eq of two constants; add idx con / con idx; sub idx con; all else top (D-IDX).
  mops            `mopL` StepsCheckL.lean:95-105 (X-MOP, X-TEST; `xoff` = ParL.xoff, true here); `notL` :70-73.
  tests           `refineL` StepsCheckL.lean:108-116, on the box AFTER the check, which is at the box before the test.
  D-LOAD          `ldRef` StepsCheckL.lean:125-128 with `ioff` :119-122 (D-ZERO: a constant index read as idx + k when zi), under
                  ParL.dload: chkK's load StepsCheckK.lean:69-71, chkLet's load :39-43.
  D-STORE         chkK's OWN `.store` refines the box as a load does: StepsCheckK.lean:72-75 (`ldRef` at :74), and chkLet's store
                  :44-47 (`ldRef` at :46), both under ParL.dload. chkL's store does NOT (StepsCheckL.lean:207-209). Every store in
                  this log is into the user_args capability, whose length word is not the claim's, so D-STORE refines nothing here
                  (the model control `D-STORE alone off` below shows it).
  let-blocks      chkK's letE StepsCheckK.lean:63-68: a first part that is a `ret` is chkL's (:65-66); any other first part is
                  checked by `chkLet` (:30-57) at s + 7 (:67-68; the printer's `LET{@n` is that price, cost of a letE = 7, :126);
                  inside it a `ret` checks and hands its words AND ITS BOX on to the continuation (:33; the printer's `}@n`); a
                  letE whose first part is not a ret is refused (:34-38); an `app` is refused unless the box is empty (:48); a
                  `case` is refused (:53); a load at a NEGATIVE CONSTANT index (`negIdx`, :20-22) is a FAULT leaf, accepted after
                  its own price check (:39-41). chkK's own load (:69-71) has NO negIdx arm: a FAULT leaf outside a let-block
                  would walk on into code the printer did not print, and the model refuses it.
  calls           `callOkL` StepsCheckL.lean:182-194 (chkK's app, StepsCheckK.lean:76-80): the callee word a constant = ParL.idx;
                  the label word a constant with a claim; the word count P.n; the callee not zi; `xOk` :160-164 (X-CALL);
                  `dOk` :168-171 (D-CALL); `fitsL` :177-178 at the box's four corners with `xval` :154-157 and `dcut` :174.
  entry words     `entryL` StepsCheckL.lean:226-228: word 0 = con k; px = lin 0; pi = idx 0 unless zi; pl = len; else top.
  CHECK           every node: `B.empty || price <= low a rx rd B` (Box.empty and low: StepsCheck2.lean:93, :101). The printer prints
                  the price at every test, load, store, let bracket and path end; an unprinted node (a mop, a letE whose first part
                  is a ret, an ite the printer folded) sits before a printed one with no box change on the taken arm, so its check is
                  implied by the next printed one; an arm the abstraction folds away has an empty box (refineL of a con).
  the start       `startL` StepsCheckL.lean:903-915 over `leadL` :888-896 and `mainL` :899: MAIN's call; label 0 zi; its x word
                  a constant; its length word the main code's word lj (`.len`).
How the printer's names map to AVL (each an assumption, printed again in the output):
  `wI` is the entry word I unchanged; `wI+c*` came through checked AOp adds/subs of constants only (arithL folds each step onto
  `idx`); `wI+c` (no `*`, c != 0) through 64-bit mop adds/subs of constants (mopL folds them onto `lin` only); `wI+c~32` is top.
  The term (Brownfield/TL_unesc_packed_fixed_mcvj.lean) has every index computation as `.prim` (AOp) and only three 64-bit mop
  add/subs; the script counts them.
The design (an input, EXEC-CLAIMS "The design"): one measure d = toNat (w_pl - w_pi), pl and pi read off the loads of the most
loaded capability; label 0 zi (D-ZERO: d = toNat w_pl); rx = 0 at every label with the least x word that passes X-CALL at every call
with full boxes and that MAIN passes as a constant; boxes FULL except where D-CALL needs an entry refinement (derived, printed with
its reason); rd the least for which least_a reaches a fixpoint (a binary search over rd; the fixpoint test is exact: the checks are
difference constraints, so a table that still moves after 2n + 4 rounds has a positive cycle); the return label's rd 0 if its a is
then no larger.
Output lines read by step 2's generator: CLAIM (EntL's field order), START, BOUND, CHECKED, C1..C5; every other line starts with '#'.
usage (from brownfield/): python3 -I -B probes/steps2/unesc_claims.py LOG [OUT] [--compare OTHER.out]
Exit 0 iff every path passes, the start is accepted and every control came out as a control should (C1-C4 refuse, C5 within).
"""
import os, random, re, sys

M64 = 2 ** 64
TOP = ('top',)
LEN = ('len',)
HERE = os.path.dirname(os.path.abspath(__file__))
BROWN = os.path.normpath(os.path.join(HERE, '..', '..'))

OUT = []

def say(s=''):
    OUT.append(s)
    print(s)

def s64(w):
    w %= M64
    return w - M64 if w >= 2 ** 63 else w

def sub(x, c):
    """Nat subtraction, as Lean's on Nat"""
    return x - c if x >= c else 0

def mstr(v):
    return 'M' if v == M64 else str(v)

# ---------------------------------------------------------------- the printer's values, parsed (dn_claims.py's parser, unchanged)
class Src:
    def __init__(self, s):
        self.s, self.i = s, 0

    def peek(self, t):
        return self.s.startswith(t, self.i)

    def eat(self, t):
        if not self.s.startswith(t, self.i):
            raise ValueError(f'expected {t!r} at {self.i}: {self.s[self.i:self.i + 60]!r}')
        self.i += len(t)

    def rx(self, pat):
        m = re.compile(pat).match(self.s, self.i)
        if m:
            self.i = m.end()
        return m

    def token(self):
        j = self.s.find(' ', self.i)
        j = len(self.s) if j < 0 else j
        t = self.s[self.i:j]
        self.i = j
        return t

def value(p):
    if p.peek('<'):
        p.eat('<')
        m = p.rx(r'VIRL2\.MOp\.(\w+)')
        if m:
            params = []
            while p.peek(' ('):
                p.eat(' (')
                j = p.s.index(')', p.i)
                params.append(p.s[p.i:j])
                p.i = j + 1
            p.eat(' ')
            args = []
            if not p.peek('>'):
                args.append(value(p))
                while p.peek(', '):
                    p.eat(', ')
                    args.append(value(p))
            p.eat('>')
            return ('mop', m.group(1), tuple(params), tuple(args))
        m = p.rx(r'M(\d+)\[')
        if m:
            ix = value(p)
            p.eat(']')
            p.eat('>')
            return ('cell', int(m.group(1)), ix)
        u = value(p)
        p.eat(' ')
        op = p.token()
        p.eat(' ')
        v = value(p)
        p.eat('>')
        return ('aop', op, u, v)
    if p.peek('['):
        p.eat('[')
        t = tst(p)
        p.eat(']')
        return t
    m = p.rx(r'w(\d+)([+-]\d+)~32')
    if m:
        return ('nar', int(m.group(1)), int(m.group(2)))
    m = p.rx(r'w(\d+)([+-]\d+)?(\*)?')
    if m:
        return ('lin', int(m.group(1)), int(m.group(2) or 0), bool(m.group(3)))
    m = p.rx(r'-?\d+')
    if m:
        return ('num', int(m.group(0)))
    if p.peek('?'):
        p.eat('?')
        return TOP
    raise ValueError(f'no value at {p.i}: {p.s[p.i:p.i + 60]!r}')

def tst(p):
    if p.peek('!('):
        p.eat('!(')
        t = tst(p)
        p.eat(')')
        return ('not', t)
    u = value(p)
    p.eat(' ')
    op = p.token()
    p.eat(' ')
    v = value(p)
    m = re.fullmatch(r'VIRL2\.Cmp\.(\w+)\.VIRL2\.Width\.(\w+)', op)
    if m:
        return ('cmp', m.group(1), m.group(2), u, v)
    return ('aopt', op, u, v)

def show(t):
    k = t[0]
    if k == 'top':
        return '?'
    if k == 'num':
        return str(t[1])
    if k == 'lin':
        i, c, st = t[1:]
        return (f'w{i}' if c == 0 else f'w{i}{c}' if c < 0 else f'w{i}+{c}') + ('*' if st else '')
    if k == 'nar':
        return f'w{t[1]}{"" if t[2] < 0 else "+"}{t[2]}~32'
    if k == 'mop':
        return '<VIRL2.MOp.' + t[1] + ''.join(f' ({q})' for q in t[2]) + ' ' + ', '.join(show(a) for a in t[3]) + '>'
    if k == 'cell':
        return f'<M{t[1]}[{show(t[2])}]>'
    if k == 'aop':
        return f'<{show(t[2])} {t[1]} {show(t[3])}>'
    return '[' + show_tst(t) + ']'

def show_tst(t):
    if t[0] == 'not':
        return f'!({show_tst(t[1])})'
    if t[0] == 'cmp':
        return f'{show(t[3])} VIRL2.Cmp.{t[1]}.VIRL2.Width.{t[2]} {show(t[4])}'
    return f'{show(t[2])} {t[1]} {show(t[3])}'

def parse_words(s):
    p, ws = Src(s), {}
    while p.i < len(p.s):
        m = p.rx(r'(\d+):')
        if not m:
            raise ValueError(f'words: {s[p.i:p.i + 60]!r}')
        ws[int(m.group(1))] = value(p)
        if p.i < len(p.s):
            p.eat(' ')
    return ws

def parse_items(s):
    p, out = Src(s), []
    while p.i < len(p.s):
        if p.peek('LET{@'):
            p.eat('LET{@')
            out.append(dict(kind='let', at=int(p.rx(r'\d+').group(0))))
        elif p.peek('}@'):
            p.eat('}@')
            out.append(dict(kind='endlet', at=int(p.rx(r'\d+').group(0))))
        elif p.peek('{LOAD c') or p.peek('{STORE c'):
            kind = 'load' if p.peek('{LOAD') else 'store'
            p.eat('{LOAD c' if kind == 'load' else '{STORE c')
            off = int(p.rx(r'\d+').group(0))
            p.eat(' idx=')
            ix = value(p)
            p.eat(' base=')
            base = value(p)
            p.eat(' len=')
            ln = value(p)
            p.eat('}@')
            out.append(dict(kind=kind, off=off, idx=ix, base=base, len=ln, at=int(p.rx(r'\d+').group(0))))
        else:
            neg = False
            if p.peek('NOT '):
                p.eat('NOT ')
                neg = True
            v = value(p)
            p.eat('@')
            out.append(dict(kind='test', truth=not neg, val=v, at=int(p.rx(r'\d+').group(0))))
        if p.i < len(p.s):
            p.eat(' ; ')
    return out

def show_item(it):
    k = it['kind']
    if k == 'let':
        return f'LET{{@{it["at"]}'
    if k == 'endlet':
        return f'}}@{it["at"]}'
    if k in ('load', 'store'):
        return (f'{{{k.upper()} c{it["off"]} idx={show(it["idx"])} base={show(it["base"])} len={show(it["len"])}}}@{it["at"]}')
    return ('' if it['truth'] else 'NOT ') + show(it['val']) + f'@{it["at"]}'

def parse_log(path):
    lines = open(path, encoding='utf-8').read().splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith('table length'))
    m = re.search(r'MAIN: price (\d+) f=(\S+) words\((\d+)\) ?(.*)$', lines[start])
    main = dict(price=int(m.group(1)), f=value(Src(m.group(2))), n=int(m.group(3)), words=parse_words(m.group(4)),
                text=m.group(4))
    labels, cur, i, roundtrip = {}, None, start + 1, [0, 0]
    while i < len(lines) and lines[i].strip():
        ln = lines[i]
        if ln.startswith('LABEL '):
            cur = int(ln.split()[1])
            labels[cur] = []
        else:
            m = re.match(r'  (RET|FAULT) price (\d+) \| ?(.*)$', ln)
            c = re.match(r'  (NON-TAIL \(depth \d+\) )?CALL f=(\S+) to (\S+) price (\d+) \| ?(.*)$', ln)
            if m:
                items = parse_items(m.group(3))
                labels[cur].append(dict(kind=m.group(1).lower(), price=int(m.group(2)), items=items))
                text = m.group(3)
            elif c:
                w = re.match(r'\s+words\((\d+)\) ?(.*)$', lines[i + 1])
                i += 1
                items = parse_items(c.group(5))
                labels[cur].append(dict(kind='call', nontail=bool(c.group(1)), f=value(Src(c.group(2))),
                                        to=value(Src(c.group(3))), price=int(c.group(4)), items=items,
                                        words=parse_words(w.group(2)), n=int(w.group(1)), wtext=w.group(2)))
                text = c.group(5)
                rt = ' '.join(f'{j}:{show(v)}' for j, v in sorted(labels[cur][-1]['words'].items()))
                roundtrip[1] += 1
                roundtrip[0] += rt == w.group(2).strip()
            elif ln.strip().startswith(('REFUSED', 'DEAD')):
                labels[cur].append(dict(kind='refused', text=ln.strip(), items=[]))
                text = None
            else:
                raise SystemExit(f'unparsed line {i + 1}: {ln[:100]}')
            if text is not None:
                roundtrip[1] += 1
                roundtrip[0] += ' ; '.join(show_item(it) for it in labels[cur][-1]['items']) == text.strip()
        i += 1
    return main, labels, roundtrip

# ---------------------------------------------------------------- AVL (StepsCheckL.lean 52-128)
def con(w):
    return ('con', w % M64)

def arithL(op, u, v):
    """arithL (StepsCheckL.lean:76-81); the printer's op names: + - * <s <=s == max & |"""
    if op == '==' and u[0] == 'con' and v[0] == 'con':
        return con(1 if u[1] == v[1] else 0)
    if op == '+' and u[0] == 'idx' and v[0] == 'con':
        return ('idx', u[1] + s64(v[1]))
    if op == '+' and u[0] == 'con' and v[0] == 'idx':
        return ('idx', v[1] + s64(u[1]))
    if op == '-' and u[0] == 'idx' and v[0] == 'con':
        return ('idx', u[1] - s64(v[1]))
    return TOP

PAR = dict(xoff=True)   # ParL.xoff

def mopL(q, vs):
    """mopL (StepsCheckL.lean:95-105). q: ('bin', 'add'|'sub', 'w64') | ('ofInt', 'w64') | ('cmp', op, width) | other"""
    if q == ('bin', 'add', 'w64') and len(vs) == 2 and vs[0][0] == 'lin' and vs[1][0] == 'con':
        return ('lin', (vs[0][1] + vs[1][1]) % M64)
    if q == ('bin', 'sub', 'w64') and len(vs) == 2 and vs[0][0] == 'lin' and vs[1][0] == 'con':
        return ('lin', (vs[0][1] - vs[1][1]) % M64)
    if q == ('ofInt', 'w64') and len(vs) == 1 and vs[0][0] == 'con':
        return vs[0]
    if q[0] == 'cmp' and q[2] == 'w64' and len(vs) == 2:
        op, (u, v) = q[1], vs
        if op == 'ule' and u[0] == 'con' and v[0] == 'lin':
            return ('rng', False, u[1], M64) if v[1] == 0 else TOP
        if op == 'ule' and u[0] == 'lin' and v[0] == 'con':
            return ('rng', False, 0, v[1]) if u[1] == 0 else TOP
        if op == 'ult' and u[0] == 'con' and v[0] == 'lin':
            return ('rng', False, u[1] + 1, M64) if v[1] == 0 else TOP
        if op == 'ult' and u[0] == 'lin' and v[0] == 'con':
            return ('rng', True, v[1], M64) if u[1] == 0 else TOP
        if op == 'eq' and u[0] == 'lin' and v[0] == 'con':
            c, a = u[1], v[1]
            return ('rng', False, (a - c) % M64, (a - c) % M64) if (PAR['xoff'] or c == 0) else TOP
        if op == 'eq' and u[0] == 'con' and v[0] == 'lin':
            a, c = u[1], v[1]
            return ('rng', False, (a - c) % M64, (a - c) % M64) if (PAR['xoff'] or c == 0) else TOP
    return TOP

def notL(v):
    """notL (StepsCheckL.lean:70-73)"""
    if v[0] == 'con':
        return con(1 - v[1])
    if v[0] == 'rng':
        return ('rng', not v[1], v[2], v[3])
    return TOP

def mop_key(name, params):
    ps = [q.split('.')[-1] for q in params]
    if name == 'bin' and len(ps) == 2:
        return ('bin', ps[0], ps[1])
    if name == 'ofInt' and len(ps) == 1:
        return ('ofInt', ps[0])
    return (name,) + tuple(ps)

def ev(t, env):
    """the AVL value of a printed value, the label's entry words being env (evalAL, StepsCheckL.lean:83-91)"""
    k = t[0]
    if k == 'top':
        return TOP
    if k == 'num':
        return con(t[1])
    if k == 'lin':
        _, i, c, star = t
        base = env.get(i, TOP)
        if star:
            return arithL('+', base, con(c))           # checked AOp steps: arithL folds each onto idx
        if c == 0:
            return base
        return ('lin', (base[1] + c) % M64) if base[0] == 'lin' else TOP   # 64-bit mop add/sub steps (mopL folds onto lin)
    if k == 'nar':
        return TOP
    if k == 'mop':
        return mopL(mop_key(t[1], t[2]), [ev(a, env) for a in t[3]])
    if k == 'cell':
        return TOP
    if k in ('aop', 'aopt'):
        return arithL(t[1], ev(t[2], env), ev(t[3], env))
    if k == 'not':
        return notL(ev(t[1], env))
    if k == 'cmp':
        return mopL(('cmp', t[1], t[2]), [ev(t[3], env), ev(t[4], env)])
    raise ValueError(t)

def rshow(v):
    if v[0] == 'top':
        return 'top'
    if v[0] == 'con':
        return f'con {s64(v[1])}'
    if v[0] == 'lin':
        return f'lin {s64(v[1])}'
    if v[0] == 'rng':
        return f'rng {str(v[1]).lower()} {v[2]} {mstr(v[3])}'
    if v[0] == 'len':
        return 'len'
    return f'{v[0]} {v[1]}'

# ---------------------------------------------------------------- the box (StepsCheck2.lean 75-101) and the refinements
FULL = (0, M64, 0, M64)

def empty(B):
    return B[1] < B[0] or B[3] < B[2]

def low(a, rx, rd, B):
    return a + rx * B[0] + rd * B[2]

def refineL(t, v, B):
    """refineL (StepsCheckL.lean:108-116)"""
    xl, xh, yl, yh = B
    if v[0] == 'con':
        return B if v[1] == (1 if t else 0) else (1, 0, yl, yh)
    if v[0] == 'rng':
        n, a, b = v[1:]
        if t != n:
            return (max(xl, a), min(xh, b), yl, yh)
        if a <= xl:
            return (max(xl, b + 1), xh, yl, yh)
        if xh <= b:
            return (xl, min(xh, sub(a, 1)), yl, yh)
        return B
    return B

def ioff(zi, v):
    """ioff (StepsCheckL.lean:119-122)"""
    if v[0] == 'idx':
        return v[1]
    if v[0] == 'con':
        return s64(v[1]) if zi else None
    return None

def ldRef(dl, zi, vl, vi, B):
    """ldRef (StepsCheckL.lean:125-128): D-LOAD; D-STORE uses it too (StepsCheckK.lean:46, :74)"""
    c = ioff(zi, vi)
    if dl and vl == LEN and c is not None and c >= 0:
        return (B[0], B[1], max(B[2], c + 1), B[3])
    return B

def negIdx(v):
    """negIdx (StepsCheckK.lean:20-22)"""
    return v[0] == 'con' and s64(v[1]) < 0

def xOk(v, B, l, h):
    """xOk (StepsCheckL.lean:160-164)"""
    if v[0] == 'lin':
        m = (-v[1]) % M64
        return m <= B[0] and l + m <= B[0] and B[1] <= h + m
    if v[0] == 'con':
        return l <= v[1] <= h
    return False

def xval(v, X):
    """xval (StepsCheckL.lean:154-157)"""
    if v[0] == 'lin':
        return sub(X, (-v[1]) % M64)
    if v[0] == 'con':
        return v[1]
    return 0

def dOk(zi, vi, vl, B, l, h):
    """dOk (StepsCheckL.lean:168-171): (verdict, c)"""
    c = ioff(zi, vi)
    if c is None or vl != LEN:
        return False, c
    return (0 <= c and c <= B[2] and l + c <= B[2] and B[3] <= h + c), c

def dcut(zi, vi):
    """dcut (StepsCheckL.lean:174)"""
    c = ioff(zi, vi)
    return max(0 if c is None else c, 0)

def entry(k, e, n, idx=0):
    """entryL (StepsCheckL.lean:226-228): word n is the dispatcher's own index"""
    env = {}
    for i in range(n):
        if i == 0:
            env[i] = con(k)
        elif i == e['px']:
            env[i] = ('lin', 0)
        elif (not e['zi']) and i == e['pi']:
            env[i] = ('idx', 0)
        elif i == e['pl']:
            env[i] = LEN
        else:
            env[i] = TOP
    env[n] = con(idx)
    return env

RULES = dict(dload=True, dstore=True)   # ParL.dload governs both; `dstore` is a model-only split (no Lean field)
IDX = 0                                  # ParL.idx: the dispatcher's table index (nt = 1)

# ---------------------------------------------------------------- chkK along one printed path
def walk(k, p, T, n, rules):
    """chkK's checks along one printed path of label k under the table T (each claim's words, zi and box; not its a or rates).
    Returns (checks, end): checks = [(price, box before the node, what)]; end = ('ok', why) | ('empty', at) |
    ('refused', why, info) | ('call', price, box, callee, x value, dcut)."""
    e = T[k]
    zi = e['zi']
    env = entry(k, e, n)
    B = e['B']
    checks, depth = [], 0
    if p['kind'] == 'refused':
        return checks, ('refused', p['text'], None)
    items = p['items']
    for j, it in enumerate(items):
        if empty(B):
            return checks, ('empty', it['at'])
        checks.append((it['at'], B, show_item(it)[:90]))
        kind = it['kind']
        if kind == 'test':
            B = refineL(it['truth'], ev(it['val'], env), B)
        elif kind == 'load':
            vi = ev(it['idx'], env)
            if p['kind'] == 'fault' and j == len(items) - 1:
                if depth < 1:
                    return checks, ('refused', f'FAULT at {it["at"]} outside a let-block: chkK\'s load (StepsCheckK.lean:69-71) '
                                               'has no negIdx arm and walks on into code the printer did not print', None)
                if not negIdx(vi):
                    return checks, ('refused', f'FAULT at {it["at"]} on an index that is not a negative constant: {rshow(vi)}', None)
                return checks, ('ok', 'negIdx')         # chkLet StepsCheckK.lean:39-41: the leaf, after its own price check
            B = ldRef(rules['dload'], zi, ev(it['len'], env), vi, B)
        elif kind == 'store':
            B = ldRef(rules['dload'] and rules['dstore'], zi, ev(it['len'], env), ev(it['idx'], env), B)
        elif kind == 'let':
            depth += 1
            if depth > 1:
                return checks, ('refused', f'a let-block inside a let-block at {it["at"]}: chkLet refuses it (StepsCheckK.lean:38)', None)
        elif kind == 'endlet':
            depth -= 1
            if depth < 0:
                return checks, ('refused', f'a let close with no let at {it["at"]}', None)
    if p['kind'] == 'fault':
        return checks, ('refused', 'a FAULT path whose last item is not its faulting load', None)
    if empty(B):
        return checks, ('empty', p['price'])
    if depth != 0:
        if p['kind'] == 'call':
            return checks, ('refused', f'a call inside a let-block: chkLet\'s app accepts only an empty box (StepsCheckK.lean:48)', None)
        return checks, ('refused', 'a return inside a let-block hands on: the printer should have printed `}@`', None)
    checks.append((p['price'], B, f'{p["kind"].upper()} price {p["price"]}'))
    if p['kind'] == 'ret':
        return checks, ('ok', 'ret')
    # the call: chkK's app (StepsCheckK.lean:76-80) and callOkL (StepsCheckL.lean:182-194)
    if p['nontail']:
        return checks, ('refused', 'a call with a frame on the stack', None)
    f = ev(p['f'], env)
    if f != con(IDX):
        return checks, ('refused', f'the callee word is {rshow(f)}, not the dispatcher (idx {IDX})', None)
    ws = {j: ev(v, env) for j, v in p['words'].items()}
    av = lambda j: ws.get(j, TOP)
    if av(0)[0] != 'con':
        return checks, ('refused', f'the label word is {rshow(av(0))}', None)
    k2 = av(0)[1]
    if k2 not in T:
        return checks, ('refused', f'label {k2} has no claim', None)
    e2 = T[k2]
    if p['n'] != n:
        return checks, ('refused', f'{p["n"]} words, not {n}', None)
    if e2['zi']:
        return checks, ('refused', f'callOkL: callee {k2} is zi (StepsCheckL.lean:187)', None)
    vx = av(e2['px'])
    if not xOk(vx, B, e2['B'][0], e2['B'][1]):
        return checks, ('refused', f'xOk at the call to {k2}: its x word {e2["px"]} reads {rshow(vx)}; caller x in [{B[0]}, '
                                   f'{mstr(B[1])}], callee x in [{e2["B"][0]}, {mstr(e2["B"][1])}]', dict(why='xOk'))
    ok, c = dOk(zi, av(e2['pi']), av(e2['pl']), B, e2['B'][2], e2['B'][3])
    if not ok:
        return checks, ('refused', f'dOk at the call to {k2}: its index word {e2["pi"]} reads {rshow(av(e2["pi"]))} (ioff {c}), '
                                   f'its length word {e2["pl"]} reads {rshow(av(e2["pl"]))}; caller d in [{B[2]}, {mstr(B[3])}], '
                                   f'callee d in [{e2["B"][2]}, {mstr(e2["B"][3])}]',
                        dict(why='dOk', c=c, len_ok=av(e2['pl']) == LEN, need=None if c is None else c + e2['B'][2], have=B[2]))
    return checks, ('call', p['price'], B, k2, vx, dcut(zi, av(e2['pi'])))

def requirements(k, T, A, w):
    """the least a_k one walked path asks for (CHECK at each node; fitsL at the four corners), given the callees' a"""
    checks, end = w
    e = T[k]
    req = [s - e['rx'] * B[0] - e['rd'] * B[2] for s, B, _ in checks]
    if end[0] == 'call':
        _, s, B, k2, vx, dc = end
        e2 = T[k2]
        for X in (B[0], B[1]):
            for D in (B[2], B[3]):
                req.append(s + A[k2] + e2['rx'] * xval(vx, X) + e2['rd'] * sub(D, dc) - e['rx'] * X - e['rd'] * D)
    return max([0] + req)

def accepts(k, T, A, w):
    """chkK's verdict on one walked path with the table as written: None, or the first check that fails"""
    checks, end = w
    e = T[k]
    for s, B, what in checks:
        if not s <= low(A[k], e['rx'], e['rd'], B):
            return f'CHECK at {what}: price {s} > low {low(A[k], e["rx"], e["rd"], B)} (d box [{B[2]}, {mstr(B[3])}])'
    if end[0] == 'refused':
        return 'refused: ' + end[1]
    if end[0] == 'call':
        _, s, B, k2, vx, dc = end
        e2 = T[k2]
        for X in (B[0], B[1]):
            for D in (B[2], B[3]):
                lhs = s + A[k2] + e2['rx'] * xval(vx, X) + e2['rd'] * sub(D, dc)
                rhs = A[k] + e['rx'] * X + e['rd'] * D
                if not lhs <= rhs:
                    return f'fitsL at corner (x {mstr(X)}, d {mstr(D)}) of the call to {k2}: {lhs} > {rhs}'
    return None

def walks(labels, T, n, rules):
    return {k: [walk(k, p, T, n, rules) for p in labels[k]] for k in T}

def least_a(T, W):
    """Bellman-Ford over the difference constraints; None if the table still moves after 2n + 4 rounds (a positive cycle)"""
    A = {k: 0 for k in T}
    for it in range(2 * len(T) + 4):
        changed = False
        for k in sorted(T):
            for w in W[k]:
                r = requirements(k, T, A, w)
                if r > A[k]:
                    A[k] = r
                    changed = True
        if not changed:
            return A, it
    return None, it

def path_name(k, j, p):
    to = f' to {show(p["to"])}' if p['kind'] == 'call' else ''
    return f'path {j} ({p["kind"].upper()}{to} price {p.get("price")})'

def failing(labels, T, A, W):
    """{label: its first failing path and why}, and the count of failing paths"""
    out, nfail = {}, 0
    for k in sorted(T):
        for j, p in enumerate(labels[k]):
            r = accepts(k, T, A, W[k][j])
            if r is not None:
                nfail += 1
                out.setdefault(k, f'{path_name(k, j, p)}: {r}')
    return out, nfail

def fails_line(fl):
    return 'OK' if not fl else ' ; '.join(f'FAIL label {k}: {v}' for k, v in sorted(fl.items()))

# ---------------------------------------------------------------- concrete runs (C5): the printed paths, every test decided
class Stop(Exception):
    pass

def wbits(name):
    return int(re.search(r'w(\d+)$', name).group(1))

def cval(t, env, cells):
    """a printed value's word, with the entry words env and the cells loaded so far on this path"""
    k = t[0]
    if k == 'num':
        return t[1] % M64
    if k == 'lin':
        _, i, c, star = t
        v = env[i]
        if star:
            r = s64(v) + c
            if not (-2 ** 63 <= r < 2 ** 63):
                raise Stop('ovf')
            return r % M64
        return (v + c) % M64
    if k == 'cell':
        key = show(t[2])
        if key not in cells:
            raise SystemExit(f'a cell {key} read before any load of it on the path')
        base, v = cells[key]
        if base != 'from':
            raise SystemExit(f'a test reads a cell of {base}, whose values the log does not give')
        return v
    if k == 'mop':
        name, params, args = t[1], [q.split('.')[-1] for q in t[2]], [cval(a, env, cells) for a in t[3]]
        if name == 'ofInt':
            w = wbits(params[0])
            return s64(args[0]) % 2 ** w
        if name == 'sext' and params[0] == 'p8_32':
            x = args[0] % 256
            return (x - 256 if x >= 128 else x) % 2 ** 32
        if name == 'zext' and params[0] == 'p8_32':
            return args[0] % 256
        if name == 'bin':
            w = wbits(params[1])
            if params[0] == 'sub':
                return (args[0] - args[1]) % 2 ** w
            if params[0] == 'add':
                return (args[0] + args[1]) % 2 ** w
        raise SystemExit(f'no concrete meaning for {show(t)}')
    if k == 'cmp':
        op, w = t[1], wbits(t[2])
        a, b = cval(t[3], env, cells) % 2 ** w, cval(t[4], env, cells) % 2 ** w
        sa, sb = (a - 2 ** w if a >= 2 ** (w - 1) else a), (b - 2 ** w if b >= 2 ** (w - 1) else b)
        r = {'eq': a == b, 'ne': a != b, 'ult': a < b, 'ule': a <= b, 'slt': sa < sb, 'sle': sa <= sb}[op]
        return 1 if r else 0
    if k in ('aop', 'aopt'):
        op, a, b = t[1], cval(t[2], env, cells), cval(t[3], env, cells)
        if op == '==':
            return 1 if a == b else 0
        if op == '<=s':
            return 1 if s64(a) <= s64(b) else 0
        if op == '<s':
            return 1 if s64(a) < s64(b) else 0
        if op == '&':
            return a & b
        if op == '|':
            return a | b
        if op in ('+', '-'):
            r = s64(a) + s64(b) if op == '+' else s64(a) - s64(b)
            if not (-2 ** 63 <= r < 2 ** 63):
                raise Stop('ovf')
            return r % M64
        raise SystemExit(f'no concrete meaning for {show(t)}')
    if k == 'not':
        return (1 - cval(t[1], env, cells)) % M64          # evalW's bnot: 1 - x (Word.lean)
    raise SystemExit(f'no concrete meaning for {show(t)}')

FROM_BASE, UA_BASE = 1000, 5000

def run_conc(labels, mainp, frm, ua_len):
    """the price of one run from MAIN: MAIN's lead, then label 0's paths, each test decided on the words and the from cells.
    A load or store outside [0, len) ends the run (stepW: `.fault`), at that node's price."""
    menv = {100: FROM_BASE, 101: len(frm), 102: UA_BASE, 103: ua_len}
    caps = {FROM_BASE: 'from', UA_BASE: 'ua'}
    env = {j: cval(v, menv, {}) for j, v in mainp['words'].items()}
    total, lab, trail = mainp['price'], env[0], []
    for _ in range(10 ** 6):
        trail.append(lab)
        taken = None
        for p in labels[lab]:
            cells, ok = {}, True
            try:
                for it in p['items']:
                    if it['kind'] in ('load', 'store'):
                        i, L = cval(it['idx'], env, cells), cval(it['len'], env, cells)
                        b = caps[cval(it['base'], env, cells)]
                        if not (0 <= s64(i) < s64(L)):
                            return total + it['at'], 'fault', trail
                        if it['kind'] == 'load':
                            cells[show(it['idx'])] = (b, frm[s64(i)] if b == 'from' else None)
                    elif it['kind'] == 'test':
                        v = cval(it['val'], env, cells)
                        if v not in (0, 1):
                            raise SystemExit(f'label {lab}: a test on {v}: stepW is stuck')
                        if (v == 1) != it['truth']:
                            ok = False
                            break
            except Stop as s:
                return total + it['at'], str(s), trail
            if ok:
                taken = p
                break
        if taken is None:
            raise SystemExit(f'label {lab}: no path for {env}')
        if taken['kind'] == 'ret':
            ret_null = next(it['truth'] for it in taken['items'] if it['kind'] == 'test')
            return total + taken['price'], 'ret NULL' if ret_null else 'ret ptr', trail
        if taken['kind'] == 'fault':
            raise SystemExit('a FAULT path taken past its load')
        total += taken['price']
        env = {j: cval(v, env, {}) for j, v in taken['words'].items()}
        lab = env[0]
    raise SystemExit('no end')

def c_model(frm, size, k, ua_len):
    """sudo's loop (object-SUDO/unescape_packed_fixed.c) on the cells: 'ret NULL' | 'ret ptr' | 'fault'. A cell outside 0..255
    faults where it is first read (the hardened byte test)."""
    def rd(i):
        if not (0 <= i < len(frm)) or not (0 <= frm[i] <= 255):
            raise Stop('fault')
        return frm[i]
    isspace = lambda c: c == 32 or 9 <= c <= 13
    to, f = 0, 0
    try:
        while k != 0:
            while rd(f) != 0:
                if rd(f) == 92 and rd(f + 1) != 0 and not isspace(rd(f + 1)):
                    f += 1
                if size - to < 1:
                    return 'ret NULL'
                rd(f)
                if not (0 <= to < ua_len):
                    raise Stop('fault')
                to += 1
                f += 1
            if size - to < 1:
                return 'ret NULL'
            if not (0 <= to < ua_len):
                raise Stop('fault')
            to += 1
            k -= 1
            f += 1
        to -= 1
        if not (0 <= to < ua_len):
            raise Stop('fault')
        return 'ret ptr'
    except Stop:
        return 'fault'

def c5_inputs(size, k):
    """at least 50 byte strings with backslashes, spaces, bytes 9 to 13 and NULs; a few with no NUL (a run off the end), a few
    longer than size (NULL), two with a cell outside 0..255 (the FAULT leaves)"""
    S = lambda s: list(s.encode('latin-1'))
    fixed = [
        [], S('\0' * k), S('abc\0de\0f\0g\0'), S('a\\b\0c\\\0d\\ e\0\\\t\0'),
        S('\\\t\\\n\\\x0b\\\x0c\0\\\r\0\0\0'), S('\\ \\ \\ \0\0\0\0'), S('\\\\\\\\\\\\\\\\\\\\\0\0\0\0'),
        S('\\\0' * 4), S('\\\0\\\0\\\0\\\0\\\0'), S('abcdefghijklmnopqrstuvwxyz\0\0\0\0'), S('a b\tc\nd\x0be\x0cf\rg\0\0\0\0'),
        S('no nul at all \\ here'), S('\\'), S('\\\t'), S('\\x\\y\\z\0\\ \0\\\t\0\\\\\0'),
        [92, 220, 128, 255, 0, 200, 92, 9, 0, 0, 0], S('\\\t' * 6 + '\0\0\0\0'), S('\\\t' * 9 + '\0\0\0\0'),
        S('\\a' * 8 + '\0\0\0\0'), S(' ' * 15 + '\0\0\0\0'), S('\t\n\x0b\x0c\r\0\0\0\0'), S('a\0'), S('\\\r\\\r\0\0\0\0'),
        [97, 300, 0, 0, 0, 0], [92, 2 ** 64 - 1, 0, 0, 0, 0],
    ]
    rng = random.Random(1017)
    alpha = [92] * 5 + [32] * 3 + [9, 10, 11, 12, 13] + [0] * 3 + [97, 98, 200]
    rand = []
    while len(rand) < 40:
        s = [rng.choice(alpha) for _ in range(rng.randrange(0, 24))]
        if rng.random() < 0.6:
            s += [0] * k
        rand.append(s)
    return fixed + rand

# ---------------------------------------------------------------- the graph
def calls_of(labels):
    E = {}
    for k, ps in labels.items():
        for p in ps:
            if p['kind'] == 'call' and p['to'][0] == 'num':
                E.setdefault(k, set()).add(p['to'][1])
    return E

def reach(E, src):
    seen, todo = set(), [src]
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        todo.extend(E.get(x, ()))
    return seen

# ---------------------------------------------------------------- C4: the FAULT leaves walked on
def walk_on(labels, k):
    """label k's paths with every FAULT leaf walked on as an ordinary load (no negIdx). The code after the faulting load is
    `ret (.const (.int 0))` (read from the term below), the let-block's true arm's own return: so the walk goes on into the SAME
    continuation, with the same words and box, at the FAULT price + that return's cost (the true arm's `}@` less its test's price)."""
    out, made = [], 0
    for p in labels[k]:
        if p['kind'] != 'fault':
            out.append(p)
            continue
        items = p['items']
        li = max(i for i, it in enumerate(items) if it['kind'] == 'let')
        pre, inside, load = items[:li + 1], items[li + 1:-1], items[-1]
        key = [show_item(x) for x in pre]
        sibs = 0
        for q in labels[k]:
            if q['kind'] not in ('call', 'ret') or [show_item(x) for x in q['items'][:li + 1]] != key:
                continue
            ei = next((i for i in range(li + 1, len(q['items'])) if q['items'][i]['kind'] == 'endlet'), None)
            if ei is None:
                continue
            qin = q['items'][li + 1:ei]
            if len(qin) != len(inside) or any(a['kind'] != 'test' or b['kind'] != 'test' or show(a['val']) != show(b['val'])
                                               or a['at'] != b['at'] for a, b in zip(qin, inside)):
                continue
            r = q['items'][ei]['at'] - q['items'][ei - 1]['at']
            delta = load['at'] + r - q['items'][ei]['at']
            tail = [dict(x, at=x['at'] + delta) for x in q['items'][ei + 1:]]
            it2 = pre + inside + [dict(load)] + [dict(kind='endlet', at=load['at'] + r)] + tail
            out.append(dict(q, items=it2, price=q['price'] + delta))
            sibs += 1
            made += 1
        if sibs == 0:
            raise SystemExit(f'label {k}: no continuation found for the FAULT leaf at {load["at"]}')
    return out, made

# ---------------------------------------------------------------- main
def main():
    args = [a for a in sys.argv[1:]]
    cmp_path = None
    if '--compare' in args:
        i = args.index('--compare')
        cmp_path = args[i + 1]
        del args[i:i + 2]
    log = args[0]
    outp = args[1] if len(args) > 1 else None
    mainp, labels, rt = parse_log(log)
    say(f'# unesc_claims.py on {log} (StepsCheckK.lean\'s chkK modelled; each rule\'s line in the docstring)')
    say(f'# parser control: {rt[0]} of {rt[1]} printed item lists and word lists read back byte-equal from the parsed values')
    if rt[0] != rt[1]:
        raise SystemExit('the parser does not read the log back')
    E = calls_of(labels)
    R = reach(E, 0)
    last = max(R)
    if R != set(range(last + 1)):
        raise SystemExit(f'the labels reached from 0 are not 0..{last}: {sorted(R)}')
    labels = {k: labels[k] for k in range(last + 1)}
    n = mainp['n']
    allp = [p for k in labels for p in labels[k]]
    kinds = {}
    for p in allp:
        kinds[p['kind']] = kinds.get(p['kind'], 0) + 1
    say(f'# MAIN: price {mainp["price"]}, f={show(mainp["f"])}, {n} words: {mainp["text"]}')
    say(f'# labels reached from 0: 0..{last} ({len(R)}); paths {len(allp)}: {dict(sorted(kinds.items()))}; non-tail '
        f'{sum(p.get("nontail", False) for p in allp)}; let-blocks on paths {sum(it["kind"] == "let" for p in allp for it in p["items"])}')

    # -- the measure's words, read off the loads: the most loaded capability's length word, and its index word
    loads = [it for p in allp for it in p['items'] if it['kind'] == 'load']
    cnt = {}
    for it in loads:
        cnt[show(it['len'])] = cnt.get(show(it['len']), 0) + 1
    lw = max(cnt, key=cnt.get)
    pl = int(lw[1:])
    idxw = {it['idx'][1] for it in loads if show(it['len']) == lw and it['idx'][0] == 'lin'}
    negs = sorted({show(it['idx']) for it in loads if show(it['len']) == lw and it['idx'][0] == 'num'})
    if len(idxw) != 1:
        raise SystemExit(f'the {lw} loads index more than one word: {idxw}')
    pi = idxw.pop()
    say(f'# the measure: d = toNat (w{pl} - w{pi}): {cnt[lw]} of {len(loads)} loads have length word {lw} (the most loaded '
        f'capability), every one indexed by w{pi} plus a constant, or by the constants {negs} (the FAULT leaves); EXEC-CLAIMS names '
        f'word 11 and word 6: {"the same" if (pl, pi) == (11, 6) else "DIFFERENT"}')
    tl = os.path.join(BROWN, 'Brownfield', 'TL_unesc_packed_fixed_mcvj.lean')
    term = open(tl, encoding='utf-8').read() if os.path.exists(tl) else ''
    nmop = len(re.findall(r'\(\.m \(\.bin \.(?:add|sub) \.w64\)\)', term))
    say(f'# the term (Brownfield/TL_unesc_packed_fixed_mcvj.lean, {"read" if term else "NOT FOUND"}): 64-bit mop add/subs {nmop}; '
        f'AOp adds {term.count("(.prim .add")}, subs {term.count("(.prim .sub")}; so a `*` word is an AOp chain (arithL\'s idx), '
        f'and the mop chains are the `wI+c` (no *) words')
    # where the term's 64-bit mop add/subs show in the log: a printed `<VIRL2.MOp.bin ...>` (distinct per label) or a word
    # `wI+c` / `wI-c` with no `*` (distinct per label); the printer keeps a `*` through a mop step (UnescPaths.lean:77), so the
    # reading above holds only if these account for all of them
    def subvals(t):
        yield t
        for x in t[1:]:
            if isinstance(x, tuple) and x and isinstance(x[0], str):
                yield from subvals(x)
            elif isinstance(x, tuple):
                for y in x:
                    if isinstance(y, tuple):
                        yield from subvals(y)
    seen_bin, seen_off = set(), set()
    for k in labels:
        for p in labels[k]:
            vals = [it[f] for it in p['items'] for f in ('val', 'idx', 'len', 'base') if f in it] + list(p.get('words', {}).values())
            for v in vals:
                for u in subvals(v):
                    if u[0] == 'mop' and u[1] == 'bin':
                        seen_bin.add((k, show(u)))
                    if u[0] == 'lin' and u[2] != 0 and not u[3]:
                        seen_off.add((k, show(u)))
    say(f'# the log shows {len(seen_bin)} mop bin(s) {sorted(seen_bin)} and {len(seen_off)} unstarred offset word(s) '
        f'{sorted(seen_off)}: {len(seen_bin) + len(seen_off)} of the term\'s {nmop}'
        f'{"" if len(seen_bin) + len(seen_off) == nmop else " (NOT ALL ACCOUNTED: a `*` word may hide a mop step)"}')

    # -- zi: label 0 (MAIN calls it); the x word: the least word that passes X-CALL at every call with full boxes and that MAIN
    #    passes as a constant (startL)
    def table(px, boxes=None, rd=0):
        return {k: dict(px=px, pi=pi, pl=pl, zi=(k == 0), rx=0, rd=rd, B=(boxes or {}).get(k, FULL)) for k in labels}
    cands, why_not = [], {}
    for j in range(1, n):
        if mainp['words'].get(j, TOP)[0] != 'num':
            why_not[j] = 'MAIN does not pass a constant there (startL needs `.con`)'
            continue
        T = table(j)
        bad = [(k, jj, w[1][1]) for k in T for jj, w in enumerate(walks(labels, T, n, RULES)[k])
               if w[1][0] == 'refused' and w[1][2] and w[1][2].get('why') == 'xOk']
        if bad:
            why_not[j] = f'refused at label {bad[0][0]} {path_name(bad[0][0], bad[0][1], labels[bad[0][0]][bad[0][1]])}: {bad[0][2]}'
        else:
            cands.append(j)
    if not cands:
        raise SystemExit('no x word passes X-CALL with full boxes')
    px = cands[0]
    say(f'# the x word (rx = 0 everywhere, full x boxes): words that pass X-CALL at every call and that MAIN passes as a constant: '
        f'{cands}; px = {px} (MAIN passes {show(mainp["words"][px])})')
    for j in sorted(why_not):
        if j in (2, 3, 4):
            say(f'#   word {j} not: {why_not[j]}')

    # -- boxes: FULL, raised where D-CALL needs it (dOk: c + the callee's low end <= the caller's low end at the call)
    boxes, reasons = {}, {}
    for _ in range(4 * len(labels)):
        T = table(px, boxes)
        W = walks(labels, T, n, RULES)
        moved = False
        for k in sorted(T):
            for j, w in enumerate(W[k]):
                end = w[1]
                if end[0] != 'refused':
                    continue
                info = end[2]
                if not info or info.get('why') != 'dOk' or info['c'] is None or info['c'] < 0 or not info['len_ok']:
                    raise SystemExit(f'label {k} {path_name(k, j, labels[k][j])} refused, and no box mends it: {end[1]}')
                if T[k]['zi']:
                    raise SystemExit(f'label {k} (zi, MAIN\'s callee) would need its d box raised: {end[1]}')
                need = info['need']
                old = boxes.get(k, FULL)
                if need > old[2]:
                    boxes[k] = (old[0], old[1], need, old[3])
                    reasons[k] = (f'{path_name(k, j, labels[k][j])} reaches its call with d low end {info["have"]}, and D-CALL '
                                  f'(dOk, StepsCheckL.lean:170) needs {info["c"]} (its cut) + {T[labels[k][j]["to"][1]]["B"][2]} '
                                  f'(label {labels[k][j]["to"][1]}\'s low end) = {need}; no load on the path gives it')
                    moved = True
        if not moved:
            break
    else:
        raise SystemExit('the boxes do not settle')
    for k in sorted(boxes):
        say(f'# box: label {k} d in [{boxes[k][2]}, {mstr(boxes[k][3])}]: {reasons[k]}')
    say(f'# every other box FULL: x in [0, M], d in [0, M]')

    # -- rd: the least for which least_a reaches a fixpoint; the return label's rd 0 if its a is then no larger
    rets = [k for k in labels if labels[k] and all(p['kind'] == 'ret' for p in labels[k])]
    T0 = table(px, boxes)
    W = walks(labels, T0, n, RULES)
    refs = [(k, j, w[1][1]) for k in W for j, w in enumerate(W[k]) if w[1][0] == 'refused']
    if refs:
        raise SystemExit(f'paths refused by the design: {refs[:3]}')

    def with_rd(rd, rd_ret):
        return {k: dict(T0[k], rd=(rd_ret if k in rets else rd)) for k in T0}

    hi = sum(max(p.get('price', 0) for p in labels[k]) for k in labels) + 1
    if least_a(with_rd(hi, 0), W)[0] is None:
        raise SystemExit(f'no fixpoint even at rd = {hi}: a cycle that does not advance d')
    lo = 0
    while lo < hi:
        mid = (lo + hi) // 2
        if least_a(with_rd(mid, 0), W)[0] is not None:
            hi = mid
        else:
            lo = mid + 1
    rd = lo
    A0, it0 = least_a(with_rd(rd, 0), W)
    Ar, itr = least_a(with_rd(rd, rd), W)
    rd_ret = 0 if (Ar is None or all(A0[k] <= Ar[k] for k in A0)) else rd
    T = with_rd(rd, rd_ret)
    A, its = least_a(T, W)
    say(f'# rd = {rd}: the least rd with a fixpoint (binary search; rd - 1 has none, C1 below); the fixpoint in {its} rounds')
    say(f'# the return label(s) {rets}: rd 0 gives a {[A0[k] for k in rets]}, rd {rd} gives a '
        f'{[Ar[k] for k in rets] if Ar else None}; every other a the same: '
        f'{Ar is not None and all(A0[k] == Ar[k] for k in A0 if k not in rets)}; so rd {rd_ret} there')
    page = os.path.join(BROWN, 'PRICE-STEPS-UNESC.md')
    ptxt = open(page, encoding='utf-8').read() if os.path.exists(page) else ''
    m = re.search(r'rd = ([\d,]+)', ptxt)
    prd = int(m.group(1).replace(',', '')) if m else None
    say(f'# PRICE-STEPS-UNESC.md says rd = {m.group(1) if m else "(not found)"}: '
        f'{"EQUAL to the derived rd" if prd == rd else "DIFFERS from the derived rd " + str(rd)}; the page gives no a')

    # -- the claims, and what sets each a
    for k in sorted(T):
        e = T[k]
        b = e['B']
        say(f'CLAIM {k} {e["px"]} {e["pi"]} {e["pl"]} {str(e["zi"]).lower()} {A[k]} {e["rx"]} {e["rd"]} '
            f'{b[0]} {mstr(b[1])} {b[2]} {mstr(b[3])}')
    for k in sorted(T):
        best = max(((requirements(k, T, A, W[k][j]), j) for j in range(len(labels[k]))), key=lambda x: x[0])
        p = labels[k][best[1]]
        _, end = W[k][best[1]]
        reqs = [s - T[k]['rx'] * B[0] - T[k]['rd'] * B[2] for s, B, _ in W[k][best[1]][0]]
        how = 'its end (fitsL at the call)' if end[0] == 'call' and best[0] > max([0] + reqs) else 'a CHECK on it'
        say(f'#   a of label {k} = {A[k]}: set by {path_name(k, best[1], p)}, {how}')

    # -- the start (startL)
    e0 = T[0]
    n0 = 1 + max(v[1] - 100 for v in mainp['words'].values() if v[0] == 'lin' and v[1] >= 100)
    vlj = mainp['words'].get(e0['pl'], TOP)
    lj = vlj[1] - 100 if (vlj[0] == 'lin' and vlj[1] >= 100 and vlj[2] == 0 and not vlj[3]) else None
    mws = {j: (LEN if (lj is not None and v[0] == 'lin' and v[1] == 100 + lj and v[2] == 0 and not v[3]) else ev(v, {}))
           for j, v in mainp['words'].items()}
    f0, k0 = ev(mainp['f'], {}), mws.get(0, TOP)
    vx0 = mws.get(e0['px'], TOP)
    start_ok = (f0 == con(IDX) and k0 == con(0) and vx0[0] == 'con' and mws.get(e0['pl'], TOP) == LEN and mainp['n'] == n
                and e0['zi'])
    if not start_ok:
        say(f'# START REFUSED: f {rshow(f0)}, label {rshow(k0)}, x word {rshow(vx0)}, length word {rshow(mws.get(e0["pl"], TOP))}')
    s = mainp['price']
    say(f'START {s} {k0[1]} {lj}')
    say(f'# startL (StepsCheckL.lean:903): n0 = {n0} (the main code\'s words w100..w{99 + n0}), lj = {lj} (label 0\'s length word '
        f'w{e0["pl"]} is MAIN\'s w{100 + lj if lj is not None else "?"}), its x word w{e0["px"]} = {s64(vx0[1]) if vx0[0] == "con" else "?"}; '
        f'accepted: {start_ok}')
    say(f'BOUND {s} + {A[0]} + {e0["rd"]} * Lf = {s + A[0]} + {e0["rd"]} * Lf')
    say(f'# (Lf = the from capability\'s length word, MAIN\'s word {lj}: d at label 0 is toNat Lf.toInt, the index 0 by D-ZERO)')

    # -- every path re-checked
    fl, nfail = failing(labels, T, A, W)
    say(f'CHECKED paths={len(allp)} failing={nfail}')
    if fl:
        say(f'# failing: {fails_line(fl)}')

    # -- controls
    ctl_ok = True
    # C1 rd - 1
    T1 = {k: dict(T[k], rd=(T[k]['rd'] - 1 if T[k]['rd'] > 0 else 0)) for k in T}
    A1, it1 = least_a(T1, W)
    f1, _ = failing(labels, T1, A, W)
    say(f'C1 rd {rd} -> {rd - 1} at every label with rd > 0: '
        f'{"no fixpoint (least_a still moving after " + str(it1 + 1) + " rounds)" if A1 is None else "A FIXPOINT EXISTS"}; '
        f'with the table\'s a: {fails_line(f1)}')
    ctl_ok &= A1 is None and bool(f1)
    # C2 the largest a, less 1
    kmax = max(sorted(A), key=lambda k: A[k])
    A2 = dict(A)
    A2[kmax] = A[kmax] - 1
    f2, _ = failing(labels, T, A2, W)
    say(f'C2 label {kmax} (the largest a) a {A[kmax]} -> {A[kmax] - 1}: {fails_line(f2)}')
    ctl_ok &= set(f2) == {kmax}
    # C3 dload off
    W3 = walks(labels, T, n, dict(RULES, dload=False))
    f3, n3 = failing(labels, T, A, W3)
    say(f'C3 dload off (D-LOAD and D-STORE off, ParL.dload false): {fails_line(f3)}')
    ctl_ok &= bool(f3)
    W3s = walks(labels, T, n, dict(RULES, dstore=False))
    f3s, _ = failing(labels, T, A, W3s)
    say(f'# model control, not a Lean field: D-STORE alone off (D-LOAD kept): {fails_line(f3s)} (no store is into the from '
        f'capability)')
    # C4 the FAULT leaves walked on
    lab4, made = {}, 0
    for k in labels:
        lab4[k], m4 = walk_on(labels, k)
        made += m4
    W4 = walks(lab4, T, n, RULES)
    f4, n4 = failing(lab4, T, A, W4)
    rets0 = term.count('(.letOp .load [(.var 0), (.const (.int (-1)))] (.ret (.const (.int 0))))')
    say(f'C4 the {kinds.get("fault", 0)} FAULT leaves walked on as ordinary loads (no negIdx; {made} walked-on paths, each the leaf\'s '
        f'`ret 0` into its let-block\'s continuation): {fails_line(f4)}')
    say(f'# C4\'s reading of the code after a FAULT load, from the term: `load (-1)` then `ret (.const (.int 0))`, {rets0} times '
        f'(the let-blocks\' true arms return the same `.const (.int 0)`); its cost is the true arm\'s `}}@` less its test\'s price')
    ctl_ok &= bool(f4)
    # C5 concrete runs
    size, kk = cval(mainp['words'][1], {}, {}), cval(mainp['words'][2], {}, {})
    ins = c5_inputs(size, kk)
    rows = []
    for frm in ins:
        price, how, trail = run_conc(labels, mainp, frm, size)
        bound = s + A[0] + e0['rd'] * len(frm)
        rows.append((frm, price, how, bound, c_model(frm, size, kk, size)))
    over = [r for r in rows if r[1] > r[3]]
    agree = sum(r[2] == r[4] for r in rows)
    ends = {}
    for r in rows:
        ends[r[2]] = ends.get(r[2], 0) + 1
    big = max(rows, key=lambda r: r[1] / r[3])
    has = lambda pred: sum(any(pred(c) for c in r[0]) for r in rows)
    say(f'C5 runs={len(rows)} at size {size}, k {kk} (user_args length = size; from = the string, Lf its length): ends '
        f'{dict(sorted(ends.items()))}; the C model agrees on {agree} of {len(rows)}; over the BOUND {len(over)}; largest total / '
        f'bound = {big[1]} / {big[3]} = {big[1] / big[3]:.6f} (Lf {len(big[0])}): {"OK" if not over else "FAIL"}')
    say(f'# C5 strings with a backslash {has(lambda c: c == 92)}, a space {has(lambda c: c == 32)}, a byte 9..13 '
        f'{has(lambda c: 9 <= c <= 13)}, a NUL {has(lambda c: c == 0)}, a cell outside 0..255 {has(lambda c: not 0 <= c <= 255)}; '
        f'the largest total {max(r[1] for r in rows)}; the largest ratio\'s string {bytes(c % 256 for c in big[0])!r}')
    own = max(-(-(r[1] - s - A[0]) // len(r[0])) for r in rows if len(r[0]) > 0)
    say(f'# C5 the runs\' own rate: the least r with total <= {s + A[0]} + r * Lf for every run with Lf > 0: {own} (rd {rd}); '
        f'runs with Lf 0: {[r[1] for r in rows if len(r[0]) == 0]} (a0 + s = {s + A[0]})')
    if agree != len(rows):
        for r in rows:
            if r[2] != r[4]:
                say(f'#   C5 disagreement: {r[0]}: run {r[2]}, C model {r[4]}')
    ctl_ok &= not over and agree == len(rows)

    # -- the other log
    if cmp_path:
        other = [l for l in open(cmp_path, encoding='utf-8').read().splitlines() if l.startswith(('CLAIM ', 'START ', 'BOUND '))]
        mine = [l for l in OUT if l.startswith(('CLAIM ', 'START ', 'BOUND '))]
        oc, mc = [l for l in other if l.startswith('CLAIM ')], [l for l in mine if l.startswith('CLAIM ')]
        if oc == mc:
            say(f'# compared with {cmp_path}: the {len(mc)} CLAIM lines are EQUAL')
        else:
            say(f'# compared with {cmp_path}: the CLAIM lines DIFFER:')
            for a, b in zip(oc + [''] * len(mc), mc + [''] * len(oc)):
                if a != b:
                    say(f'#   there: {a}')
                    say(f'#   here:  {b}')
        for tag in ('START ', 'BOUND '):
            a = [l for l in other if l.startswith(tag)]
            b = [l for l in mine if l.startswith(tag)]
            say(f'# compared with {cmp_path}: {tag.strip()} {"equal" if a == b else "DIFFERS: there " + str(a) + ", here " + str(b)}')
    say(f'# ParL for Lean: nt 1, idx {IDX}, n {n}, xoff {str(PAR["xoff"]).lower()}, dload true; startL n0 {n0}, lj {lj}')
    ok = nfail == 0 and start_ok and ctl_ok
    say(f'# verdict: {"every path passes" if nfail == 0 else str(nfail) + " PATHS FAIL"}; start '
        f'{"accepted" if start_ok else "REFUSED"}; controls {"as controls should" if ctl_ok else "NOT AS EXPECTED"}')
    if outp:
        with open(outp, 'x', encoding='utf-8') as fh:
            fh.write('\n'.join(OUT) + '\n')
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
