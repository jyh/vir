#!/usr/bin/env python3
"""dn_m2_x86_map.py — STATUS-vir row 872 (PRICE-MUSL-M2-X86): how M2's hardened term maps onto v1.1.2's, whose x86 chain (rows
849–858) is the template a port would re-aim. No Lean.
usage (from brownfield/): python3 -I tools/dn_m2_x86_map.py
Both terms are built from the committed .O0.ll files in the mode of cut_planner EXTRA dn_v2_j / dn_m2_j (read, never typed; they
must be equal), split by cut_planner.blocks_of. Labels are compared with their trailing digits stripped (T numbers clang's
labels), aligned by difflib's longest matching blocks. For each aligned pair the two blocks' node counts are printed and the pair
is EQUAL-SIZE or not (a size, not an identity: two blocks of one size can differ; an equal size is where a block-lemma port by
renaming is likeliest to go through). Unaligned blocks are listed on each side. rc 0 always (a report, not a gate)."""
import difflib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import cut_planner as CP  # noqa: E402
import llvm2s1 as T  # noqa: E402


def size(t):
    return 1 + sum(size(e) for e in t) if isinstance(t, (tuple, list)) else 0


def main():
    ex = {p[0]: p for p in CP.EXTRA}
    (_a, lla, fa, _ta), (_b, llb, fb, _tb) = ex['dn_v2_j'], ex['dn_m2_j']
    if fa != fb:
        print('REFUSED: dn_v2_j and dn_m2_j flags differ')
        return 1
    pa, ia, _ = T.translate(open(os.path.join(ROOT, lla)).read(), **fa)
    pb, ib, _ = T.translate(open(os.path.join(ROOT, llb)).read(), **fb)
    ba, bb = CP.blocks_of(pa, ia), CP.blocks_of(pb, ib)
    strip = lambda l: re.sub(r'\d+$', '', l)
    sa, sb = [strip(l) for _k, l, _x in ba], [strip(l) for _k, l, _x in bb]
    print('v1.1.2 (dn_v2_j): %d blocks; M2 (dn_m2_j): %d blocks' % (len(ba), len(bb)))
    print('  v1.1.2:', ' '.join('%d:%s' % (k, l) for k, l, _x in ba))
    print('  M2:    ', ' '.join('%d:%s' % (k, l) for k, l, _x in bb))
    sm = difflib.SequenceMatcher(a=sa, b=sb, autojunk=False)
    pairs = [(i + d, j + d) for i, j, n in sm.get_matching_blocks() for d in range(n)]
    eq = 0
    for i, j in pairs:
        na, nb = size(ba[i][2]), size(bb[j][2])
        eq += na == nb
        print('  PAIR v1.1.2 b%d %s (%d nodes) ~ M2 b%d %s (%d nodes): %s' % (
            ba[i][0], ba[i][1], na, bb[j][0], bb[j][1], nb, 'EQUAL-SIZE' if na == nb else 'differ by %+d' % (nb - na)))
    ua = [ba[i] for i in range(len(ba)) if i not in {p[0] for p in pairs}]
    ub = [bb[j] for j in range(len(bb)) if j not in {p[1] for p in pairs}]
    print('ALIGNED: %d pairs, %d of them EQUAL-SIZE' % (len(pairs), eq))
    print('UNALIGNED v1.1.2: %d %s' % (len(ua), ' '.join('b%d:%s(%d)' % (k, l, size(x)) for k, l, x in ua)))
    print('UNALIGNED M2: %d %s' % (len(ub), ' '.join('b%d:%s(%d)' % (k, l, size(x)) for k, l, x in ub)))
    print('LIMITS: labels and node counts only; an EQUAL-SIZE pair can still differ in a leaf; a label stem can repeat, and the '
          'alignment is difflib\'s, not a proof that the blocks do the same work.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
