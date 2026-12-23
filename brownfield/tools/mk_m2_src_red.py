#!/usr/bin/env python3
"""mk_m2_src_red.py — STATUS-vir row 600 stage 3 (PREDICTIONS-M2-SRC MR8): write attempts/SrcMvMutM.lean, the red.

A copy of Brownfield/S2B/SrcMv.lean with ONE change: the loop y1R's measure `(Lf - o).toNat` is replaced by `o.toNat`, a measure
that GROWS on every pass, so y1R's decrease obligation (the first `by omega` inside H8) must fail there and nowhere else. The
needle is y1R's own statement line, which must occur exactly once. Writes with mode 'x'.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
src = open(os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcMv.lean'), encoding='utf-8').read()
old = '    ∀ (m : Nat) (t o : Int), m = (Lf - o).toNat → 0 ≤ t → t ≤ o → o ≤ Lf → SRMv R ua fr 1 sz sa t o := by'
new = '    ∀ (m : Nat) (t o : Int), m = o.toNat → 0 ≤ t → t ≤ o → o ≤ Lf → SRMv R ua fr 1 sz sa t o := by'
if src.count(old) != 1:
    print('mk_m2_src_red: REFUSED, y1R statement line found %d times' % src.count(old), file=sys.stderr)
    sys.exit(2)
if src.count('(Lf - o).toNat') != 1:
    print('mk_m2_src_red: REFUSED, the measure occurs %d times (expected 1, y1R only)' % src.count('(Lf - o).toNat'),
          file=sys.stderr)
    sys.exit(2)
out = os.path.join(ROOT, 'attempts', 'SrcMvMutM.lean')
with open(out, 'x', encoding='utf-8') as f:
    f.write(src.replace(old, new))
print('wrote attempts/SrcMvMutM.lean (one line changed: y1R measure (Lf - o).toNat -> o.toNat)')
