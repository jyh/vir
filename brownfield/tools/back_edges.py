#!/usr/bin/env python3
"""back_edges.py — STATUS-vir row 916 (PRICE-CJSON PC4): the LOOPS of a registered term, read from T's own jumps.

usage: python3 -I tools/back_edges.py NAME        (any cwd; NAME in tools/cut_planner.py's EXTRA or PRICED)
       python3 -I tools/back_edges.py --selftest

The term is cut_planner.build's, refused unless T regenerates the registered TL file byte for byte (CP1); the blocks are
cut_planner.blocks_of's. Every JUMP leaf of a block (an `app` whose argument is `pair (int k) …`, T's form) gives an edge
src → k; a jump whose tag is not an int literal is refused. A BACK EDGE is src → k with k ≤ src; a LOOP HEADER is the target of
one. For each back edge the slots the jump changes are printed (x.i whose new value is not x.i itself), the input a measure
argument starts from.
LIMITS: tag order is T's block order, which is clang's -O0 order; a loop whose header follows its latch in that order would read
as a forward edge here (none of the selftest's programs has one). Read only: no Lean, no scoring.
--selftest: E1 the positive control, M2 (dn_m2_j): PRICE-MUSL-M2-X86-S3 (234th head, by hand) names two loops, the outer at b6
with the latch b26 and the inner b19 ⇄ b20, so the back edges are exactly 26 → 6 and 20 → 19; E2 a planted jump to tag 0 in the
last block reads a header 0; E3 a jump whose tag is a variable is refused.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


class Refuse(Exception):
    pass


def load(name):
    cwd = os.getcwd()
    os.chdir(ROOT)
    try:
        spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        return m
    finally:
        os.chdir(cwd)


CP = load('cut_planner')


def entry(name):
    reg = [p for p in list(CP.EXTRA) + list(getattr(CP, 'PRICED', [])) if p[0] == name]
    if len(reg) != 1:
        raise Refuse('%s: %d registrations in cut_planner.EXTRA + PRICED (need exactly 1)' % (name, len(reg)))
    return reg[0]


def term(name):
    nm, ll, flags, tl = entry(name)
    cwd = os.getcwd()
    os.chdir(ROOT)
    try:
        prog, info, same, n, sha, lname = CP.build(nm, ll, flags, tl)
    finally:
        os.chdir(cwd)
    if not same:
        raise Refuse('%s: T does not regenerate %s byte for byte (CP1)' % (nm, tl))
    return CP.blocks_of(prog, info), (ll, flags, tl, n, sha)


def jumps(c, out):
    t = c[0]
    if t == 'app':
        a = c[2]
        if not (a[0] == 'pair' and a[1][0] == 'int'):
            raise Refuse('a JUMP whose tag is not an int literal: %r' % (a[:2],))
        out.append((a[1][1], a[2]))
    elif t == 'letE':
        jumps(c[1], out)
        jumps(c[3], out)
    elif t == 'letOp':
        jumps(c[4], out)
    elif t == 'ite':
        jumps(c[2], out)
        jumps(c[3], out)
    return out


def slot_of(o):
    """i when o is x.i (fst ∘ snd^i of x), else None"""
    k = 0
    if not (isinstance(o, tuple) and o[0] == 'fst'):
        return None
    o = o[1]
    while isinstance(o, tuple) and o[0] == 'snd':
        k, o = k + 1, o[1]
    return k if o == ('var', 'x') else None


def changed(rest):
    """the slots x.i (i ≥ 1) a jump's argument tuple does not pass through unchanged"""
    out, i = [], 1
    while isinstance(rest, tuple) and rest[0] == 'pair':
        if slot_of(rest[1]) != i:
            out.append((i, rest[1]))
        rest, i = rest[2], i + 1
    return out


def edges(blocks):
    out = []
    for tag, lab, body in blocks:
        for k, rest in jumps(body, []):
            out.append((tag, k, rest))
    return out


def report(name, short):
    blocks, (ll, flags, tl, n, sha) = term(name)
    es = edges(blocks)
    labels = {t: l for t, l, _ in blocks}
    back = sorted({(s, k) for s, k, _ in es if k <= s})
    print('%s: T %s %s; CP1 IDENTICAL to %s (%d B sha256/12=%s); %d blocks, %d jump leaves' % (
        name, ll, ' '.join(CP.flag_argv(flags)), tl, n, sha, len(blocks), len(es)))
    print('BACK EDGES %d: %s' % (len(back), ', '.join('b%d %s -> b%d %s' % (s, labels[s], k, labels[k]) for s, k in back)))
    heads = sorted({k for _, k in back})
    print('LOOP HEADERS %d: %s' % (len(heads), ', '.join('b%d %s' % (k, labels[k]) for k in heads)))
    seen = set()
    for s, k, rest in es:
        if k <= s and (s, k, repr(rest)) not in seen:
            seen.add((s, k, repr(rest)))
            print('  b%d -> b%d changes %s' % (s, k, ', '.join('x.%d := %s' % (i, short(v)) for i, v in changed(rest)) or 'nothing'))
    print('LIMITS: back edge = a jump to a tag <= its own (clang -O0 block order); read only, no Lean.')
    return back


def selftest():
    fails = []
    blocks, _ = term('dn_m2_j')
    back = sorted({(s, k) for s, k, _ in edges(blocks)})
    back = [e for e in back if e[1] <= e[0]]
    if back != [(20, 19), (26, 6)]:
        fails.append('E1: dn_m2_j back edges %s, the page names [(20, 19), (26, 6)]' % back)
    t, lab, body = blocks[-1]
    planted = ('letOp', 'add', [('int', 0)], 'zz', ('app', ('var', 'self'), ('pair', ('int', 0), ('int', 0))))
    if (t, 0) not in [(s, k) for s, k, _ in edges(blocks[:-1] + [(t, lab, ('ite', ('bool', True), planted, body))])]:
        fails.append('E2: a planted jump to tag 0 was not read')
    try:
        jumps(('app', ('var', 'self'), ('pair', ('var', 'k'), ('int', 0))), [])
        fails.append('E3: a variable tag was not refused')
    except Refuse:
        pass
    for f in fails:
        print('SELFTEST FAIL', f)
    print('SELFTEST %s: %d of 3 arms' % ('PASS' if not fails else 'FAIL', 3 - len(fails)))
    return 0 if not fails else 1


def main(argv):
    if argv[1:2] == ['--selftest']:
        return selftest()
    if len(argv) != 2:
        print(__doc__)
        return 2
    BM = load('block_map')
    report(argv[1], BM.short)
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except (Refuse, CP.Refuse) as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
