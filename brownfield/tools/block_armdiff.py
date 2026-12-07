#!/usr/bin/env python3
"""block_armdiff.py — compare two blocks of two T terms ARM BY ARM, under a slot map DERIVED from the blocks (row 843).

usage: python3 -I tools/block_armdiff.py NAME:K NAME:K   (NAME a cut_planner.EXTRA row, K a block index of T's dispatcher)
       python3 -I tools/block_armdiff.py --labels NAME...  (each block's label, token count, loads and stores)
       python3 -I tools/block_armdiff.py --selftest

PRICE-MUSL-DN-0B §1 left a template question open: is musl's inner copy (`while (--j) *dest++ = *++p;`) a near-port of a copy
already proved? A whole-block token diff cannot say: every jump rebuilds the whole state tuple, so two programs with different
slot counts differ on every jump whatever their operations do (row 843 measured ratio 0.49 on two blocks that differ in two
steps per arm). This tool compares what the blocks DO:

  * each block is cut into ARMS (root-to-leaf paths through its `ite`s); a `letE`'s bound code is ONE atomic step, printed whole
    (the poison join's probe), so the walk never refuses a shape cut_planner.arms refuses;
  * bound names are numbered in binding order within the arm (nested binders included), so SSA names never differ;
  * a JUMP is its target tag plus the slots it CHANGES (tuple entry i is unchanged iff it is `x.i`); the unchanged tail, whose
    length is the program's state width, is dropped;
  * the SLOT MAP from A to B is derived, never typed: the two blocks' lines are aligned by shape (bound names numbered, every slot
    masked, jumps excluded) and the slots of shape-equal lines are paired position by position. A slot that pairs two ways
    REFUSES (rc 2); so does a term T does not regenerate byte for byte (cut_planner.build).

Each A arm is printed beside the B arm closest to it (difflib ratio), with the steps that differ. LIMITS (printed with every
verdict): an arm pairing is by similarity, not by a proof of correspondence; the map covers only slots that occur on shape-equal
lines; equal steps are equal TEXT under the map, which is syntactic identity, not equivalence.
"""
import difflib, importlib.util, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def _cp():
    spec = importlib.util.spec_from_file_location('cut_planner', os.path.join(HERE, 'cut_planner.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


CP = _cp()
T = CP.T
sh = CP.short


def opd(o):
    """block_map.short, but a bound variable prints as %name (slot projections of x stay x.i)."""
    t = o[0]
    if t == 'var':
        return 'x' if o[1] == 'x' else '%' + str(o[1])
    if t == 'prim':
        return '%s[%s]' % (o[1], ', '.join(opd(a) for a in o[2]))
    if t == 'pair':
        return '(' + ', '.join(opd(e) for e in tuple_elems(o)) + ')'
    if t in ('fst', 'snd'):
        s = sh(o)
        if re.fullmatch(r'x\.\d+\+?', s):
            return s
        return '%s(%s)' % (t, opd(o[1]))
    return sh(o)
LIMITS = ('LIMITS: arms are paired by similarity, not a proof of correspondence; the slot map covers only slots on shape-equal '
          'lines; an equal step is equal TEXT under the map (syntactic), not an equivalence.')


class Refuse(Exception):
    pass


_CACHE = {}


def load(name):
    if name in _CACHE:
        return _CACHE[name]
    rows = [r for r in CP.EXTRA if r[0] == name]
    if len(rows) != 1:
        raise Refuse('%s: %d cut_planner.EXTRA rows (need exactly 1)' % (name, len(rows)))
    nm, ll, flags, tl = rows[0]
    prog, info, same, n, sha, body = CP.build(nm, ll, flags, tl)
    if not same:
        raise Refuse('%s: T does not regenerate %s byte for byte' % (nm, tl))
    entry = prog
    while entry[0] in ('letOp', 'letE'):
        entry = entry[4] if entry[0] == 'letOp' else entry[3]
    _CACHE[name] = (CP.blocks_of(prog, info), list(entry[1][2]), tl, sha)
    return _CACHE[name]


def block(spec):
    name, k = spec.rsplit(':', 1)
    blocks, sc, tl, sha = load(name)
    return blocks[int(k)]


def opname(c):
    return c[1] if isinstance(c[1], str) else 'm:' + repr(c[1][1])


def tuple_elems(o):
    out = []
    while isinstance(o, tuple) and o and o[0] == 'pair':
        out.append(o[1])
        o = o[2]
    return out


def jump_text(c):
    el = tuple_elems(c[2])
    if not el:
        return 'JUMP ' + opd(c[2])
    changed = ['x.%d := %s' % (i, opd(e)) for i, e in enumerate(el) if i >= 1 and sh(e) != 'x.%d' % i]
    return 'JUMP tag=%s {%s}' % (sh(el[0]).strip('(,)'), ' '.join(changed))


def code_text(c):
    t = c[0]
    if t == 'ret':
        return 'ret ' + opd(c[1])
    if t == 'app':
        return jump_text(c)
    if t == 'letE':
        return 'letE %%%s := {%s}; %s' % (c[2], code_text(c[1]), code_text(c[3]))
    if t == 'letOp':
        return 'letOp %%%s %s [%s]; %s' % (c[3], opname(c), ', '.join(opd(a) for a in c[2]), code_text(c[4]))
    if t == 'ite':
        return 'ite %s {%s} {%s}' % (opd(c[1]), code_text(c[2]), code_text(c[3]))
    raise Refuse('an unknown node %r' % (t,))


def arms(c, pre=()):
    t = c[0]
    if t == 'ret':
        yield pre + ('ret ' + opd(c[1]),)
    elif t == 'app':
        yield pre + (jump_text(c),)
    elif t == 'letE':
        yield from arms(c[3], pre + ('letE %%%s := {%s}' % (c[2], code_text(c[1])),))
    elif t == 'letOp':
        yield from arms(c[4], pre + ('letOp %%%s %s [%s]' % (c[3], opname(c), ', '.join(opd(a) for a in c[2])),))
    elif t == 'ite':
        yield from arms(c[2], pre + ('ite %s then' % opd(c[1]),))
        yield from arms(c[3], pre + ('ite %s else' % opd(c[1]),))
    else:
        raise Refuse('an unknown node %r' % (t,))


def tk(s):
    return [t for t in re.split(r'([()\[\],:;{}]|\s+)', s) if t and not t.isspace()]


def is_slot(t):
    return re.fullmatch(r'x\.\d+', t) is not None


def renamer(lines):
    """bound names -> v0, v1, … in binding order (a binder is the token after `letE` or `letOp`, nested ones included)."""
    nm = {}
    for ln in lines:
        ts = tk(ln)
        for i, t in enumerate(ts[:-1]):
            if t in ('letE', 'letOp') and ts[i + 1].startswith('%') and ts[i + 1] not in nm:
                nm[ts[i + 1]] = 'v%d' % len(nm)
    return nm


def norm(line, nm, smap):
    out = []
    for t in tk(line):
        t = nm.get(t, t)
        if is_slot(t):
            t = smap.get(t, t)
        out.append(t)
    return ' '.join(out)


def derive_map(a, b):
    """A→B slot pairs from shape-equal non-jump lines of the two blocks' arms; refuses a slot that pairs two ways."""
    la = [s for arm in arms(a) for s in arm]
    lb = [s for arm in arms(b) for s in arm]
    na, nb = renamer(la), renamer(lb)

    def shape(s, nm):
        if s.startswith('JUMP'):
            return 'JUMP'
        return ' '.join('x.?' if is_slot(t) else nm.get(t, t) for t in tk(s))
    sa, sb = [shape(s, na) for s in la], [shape(s, nb) for s in lb]
    smap, bad, n = {}, [], 0
    for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, sa, sb, autojunk=False).get_opcodes():
        if op != 'equal':
            continue
        for i, j in zip(range(i1, i2), range(j1, j2)):
            if sa[i] == 'JUMP':
                continue
            for x, y in zip([t for t in tk(la[i]) if is_slot(t)], [t for t in tk(lb[j]) if is_slot(t)]):
                n += 1
                if smap.get(x, y) != y:
                    bad.append((x, smap[x], y))
                smap[x] = y
    if bad:
        raise Refuse('a slot pairs two ways: %s' % sorted(set(bad)))
    return smap, n


def compare(A, B, out=print):
    (ka, la_, a), (kb, lb_, b) = block(A), block(B)
    smap, n = derive_map(a, b)
    out('== %s (b%d %s) vs %s (b%d %s)' % (A, ka, la_, B, kb, lb_))
    out('SLOT MAP (derived from %d slot pairs): %s' % (n, ', '.join('%s->%s' % kv for kv in sorted(smap.items(), key=lambda kv: int(kv[0][2:]))) or '(none)'))
    AA = [[norm(s, renamer(arm), smap) for s in arm] for arm in arms(a)]
    BB = [[norm(s, renamer(arm), {}) for s in arm] for arm in arms(b)]
    out('ARMS: A %d, B %d' % (len(AA), len(BB)))
    total = 0
    res = []
    for i, x in enumerate(AA):
        j = max(range(len(BB)), key=lambda m: difflib.SequenceMatcher(None, x, BB[m], autojunk=False).ratio())
        y = BB[j]
        ops = [o for o in difflib.SequenceMatcher(None, x, y, autojunk=False).get_opcodes() if o[0] != 'equal']
        eq = len(x) - sum(i2 - i1 for _, i1, i2, _, _ in ops)
        out('-- A arm %d (%d steps) ~ B arm %d (%d steps): %d equal, %d differ' % (i, len(x), j, len(y), eq, len(x) - eq))
        for op, i1, i2, j1, j2 in ops:
            for s in x[i1:i2]:
                out('     - ' + s[:170])
            for s in y[j1:j2]:
                out('     + ' + s[:170])
        total += len(x) - eq
        res.append((i, j, len(x), eq, ops))
    out('DIFFERING A STEPS: %d over %d arms' % (total, len(AA)))
    out(LIMITS)
    return smap, res


def labels(names, out=print):
    for name in names:
        blocks, sc, tl, sha = load(name)
        out('== %s (%s sha256/12 %s)' % (name, tl, sha))
        for k, lab, c in blocks:
            s = T.lean_code(c, sc)
            out('  b%-3d %-22s tokens %6d  loads %2d stores %2d' % (
                k, lab, len([t for t in re.split(r'([()\[\],]|\s+)', s) if t and not t.isspace()]),
                len(re.findall(r'\.letOp \.load ', s)), len(re.findall(r'\.letOp \.store ', s))))


def selftest():
    fails = []

    def expect(c, msg):
        print(('  ok   ' if c else '  FAIL ') + msg)
        if not c:
            fails.append(msg)
    q = lambda *a, **k: None
    # A1: a block against itself: the identity map, every arm equal to its own index
    smap, res = compare('strlcpy_mcvj:3', 'strlcpy_mcvj:3', out=q)
    expect(all(k == v for k, v in smap.items()) and all(i == j and eq == n for i, j, n, eq, _ in res),
           'A1 self-comparison: identity map, every arm paired with itself, 0 differing steps')
    # A2: the musl body against strlcpy's: the map is derived (not the identity), and every A arm differs (the read offset)
    smap, res = compare('dn_v2_j:22', 'strlcpy_mcvj:3', out=q)
    expect(smap and any(k != v for k, v in smap.items()), 'A2 musl b22 vs strlcpy b3: a non-identity map is derived')
    expect(all(n - eq >= 1 for _, _, n, eq, _ in res), 'A2 every musl arm has a differing step against strlcpy')
    # A3 (the mutant of the map): with the map withheld, the same pair differs on strictly MORE steps
    a, b = block('dn_v2_j:22')[2], block('strlcpy_mcvj:3')[2]
    AA = [[norm(s, renamer(arm), {}) for s in arm] for arm in arms(a)]
    BB = [[norm(s, renamer(arm), {}) for s in arm] for arm in arms(b)]
    nomap = sum(min(len(x) - sum(i2 - i1 for o, i1, i2, _, _ in difflib.SequenceMatcher(None, x, y, autojunk=False).get_opcodes() if o == 'equal') for y in BB) for x in AA)
    withmap = sum(n - eq for _, _, n, eq, _ in res)
    expect(nomap > withmap, 'A3 withholding the derived map raises the differing steps (%d > %d)' % (nomap, withmap))
    # A4: a two-way pairing refuses (a block whose slot pairs conflict with itself under a swap is built by hand)
    try:
        x = ('ite', ('prim', 'eq', [('fst', ('snd', ('var', 'x'))), ('int', 0)]),
             ('ret', ('fst', ('snd', ('var', 'x')))), ('ret', ('fst', ('snd', ('var', 'x')))))
        y = ('ite', ('prim', 'eq', [('fst', ('snd', ('var', 'x'))), ('int', 0)]),
             ('ret', ('fst', ('snd', ('snd', ('var', 'x'))))), ('ret', ('fst', ('snd', ('var', 'x')))))
        derive_map(x, y)
        expect(False, 'A4 a slot that pairs two ways refuses')
    except Refuse:
        expect(True, 'A4 a slot that pairs two ways refuses')
    # A5: a changed slot's INDEX is mapped too: v1.1.1's copy body against v1.1.2's differs only in each jump's target tag
    smap, res = compare('dn_v1_j:20', 'dn_v2_j:22', out=q)
    a, b = block('dn_v1_j:20')[2], block('dn_v2_j:22')[2]
    A_ = [[norm(s, renamer(arm), smap) for s in arm] for arm in arms(a)]
    B_ = [[norm(s, renamer(arm), {}) for s in arm] for arm in arms(b)]
    only_tag = all(len(ops) == 1 and ops[0][2] - ops[0][1] == 1 and ops[0][4] - ops[0][3] == 1 and
                   re.sub(r'tag=\d+', 'tag', A_[i][ops[0][1]]) == re.sub(r'tag=\d+', 'tag', B_[j][ops[0][3]])
                   for i, j, n, eq, ops in res)
    expect(only_tag, 'A5 dn v1 b20 vs v2 b22: each arm differs in ONE step, its jump, and only in the target tag')
    # A6: a numeric SSA binder never renames a constant: `%0 := add[x.1, (0,)]` and `%a := add[x.1, (0,)]` print alike
    x = ('letOp', 'add', [('fst', ('snd', ('var', 'x'))), ('int', 0)], '0', ('ret', ('var', '0')))
    y = ('letOp', 'add', [('fst', ('snd', ('var', 'x'))), ('int', 0)], 'a', ('ret', ('var', 'a')))
    xa, ya = list(arms(x))[0], list(arms(y))[0]
    expect([norm(s, renamer(xa), {}) for s in xa] == [norm(s, renamer(ya), {}) for s in ya],
           'A6 a binder named 0 leaves the constant 0 alone')
    print('selftest: %s' % ('PASS (7 of 7)' if not fails else 'FAIL %d of 7' % len(fails)))
    return 1 if fails else 0


def main(argv):
    try:
        if argv[1:2] == ['--selftest']:
            return selftest()
        if argv[1:2] == ['--labels']:
            labels(argv[2:])
            return 0
        if len(argv) != 3:
            print(__doc__)
            return 2
        compare(argv[1], argv[2])
        return 0
    except Refuse as e:
        print('REFUSE: %s' % e)
        return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
