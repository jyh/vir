"""row 863: where T's hardened term for M2 differs from v1.1.1's, block by block, by T's own translate and cut_planner's blocks_of.

usage (from brownfield/): python3 -I object-MUSL/dn_m2_blocks_863.py
Both terms are built from the committed .O0.ll files in the mode of cut_planner EXTRA dn_v1_j / dn_m2_j (read, never typed; they
must be equal). Prints: the TL files' sizes and how many of their lines differ once M2's name is aligned to v1's; whether the labels,
the layout and the entry prelude are equal; then each block whose term differs, with its node counts and every differing leaf
pair (a leaf is a non-sequence; a pair is printed once). A block whose pairs are all fresh-binder suffixes is a RENAMING only.
rc 0 always (a report, not a gate)."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, 'tools'))
import cut_planner as CP  # noqa: E402
import llvm2s1 as T  # noqa: E402


def size(t):
    return 1 + sum(size(e) for e in t) if isinstance(t, (tuple, list)) else 0


def leaves(x, y, acc):
    if isinstance(x, (tuple, list)) and isinstance(y, (tuple, list)) and len(x) == len(y):
        for u, v in zip(x, y):
            leaves(u, v, acc)
    elif x != y:
        acc.append((CP.short(x)[:160] if isinstance(x, (tuple, list)) else repr(x),
                    CP.short(y)[:160] if isinstance(y, (tuple, list)) else repr(y)))


def main():
    ex = {p[0]: p for p in CP.EXTRA}
    (_n1, ll1, f1, tl1), (_n2, ll2, f2, tl2) = ex['dn_v1_j'], ex['dn_m2_j']
    if f1 != f2:
        print('REFUSED: dn_v1_j and dn_m2_j flags differ')
        return 1
    a = open(os.path.join(ROOT, tl1), encoding='utf-8').read()
    b = open(os.path.join(ROOT, tl2), encoding='utf-8').read()
    la, lb = a.split('\n'), b.replace('dn_expand_m2_mcvj', 'dn_expand_mcvj').split('\n')
    print('TL: %s %d B, %d lines; %s %d B, %d lines; lines differing with the name aligned: %d' % (
        tl1, len(a.encode()), len(la), tl2, len(b.encode()), len(lb), sum(1 for x, y in zip(la, lb) if x != y)
        + abs(len(la) - len(lb))))
    pa, ia, _ = T.translate(open(os.path.join(ROOT, ll1)).read(), **f1)
    pb, ib, _ = T.translate(open(os.path.join(ROOT, ll2)).read(), **f2)
    ba, bb = CP.blocks_of(pa, ia), CP.blocks_of(pb, ib)
    ea, eb, pre = pa, pb, True
    while ea[0] in ('letOp', 'letE') and eb[0] == ea[0]:
        pre = pre and ea[:-1] == eb[:-1]
        ea, eb = (ea[4], eb[4]) if ea[0] == 'letOp' else (ea[3], eb[3])
    print('blocks: %d and %d; labels equal: %s; layout equal: %s; entry prelude equal: %s' % (
        len(ba), len(bb), ia['labels'] == ib['labels'], ia.get('layout') == ib.get('layout'), pre))
    nd = 0
    for (k, l1, xa), (_k, l2, xb) in zip(ba, bb):
        if xa == xb and l1 == l2:
            continue
        nd += 1
        acc = []
        leaves(xa, xb, acc)
        pairs = sorted(set(acc))
        print('  block %d %s: nodes %d -> %d; %d differing leaf positions, %d distinct pairs:' % (
            k, l1 if l1 == l2 else l1 + '/' + l2, size(xa), size(xb), len(acc), len(pairs)))
        for p, q in pairs:
            print('    v1 %s' % p)
            print('    m2 %s' % q)
    print('blocks differing: %d of %d' % (nd, len(ba)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
