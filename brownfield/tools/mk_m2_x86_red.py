#!/usr/bin/env python3
"""mk_m2_x86_red.py — STATUS-vir row 600 stage 4 (PREDICTIONS-M2-X86 MX6): write attempts/X86MvMutZ.lean, the red.

A copy of Brownfield/S2B/X86Mv.lean with ONE change, made at BOTH of its occurrences: the caller's sizing `k + 1 ≤ (Lu : Int)`
weakened to `k ≤ (Lu : Int)` (the CVE's off-by-one, a false contract: with a zero at k = Lu the trailing ' ' is written at
user_args[Lu]). mv_noFaultP's application of unesc_m2_cv_safe must then fail there, and unesc_m2_x86 passes its own weakened hzc
on unchanged. The needle must occur exactly twice. Writes with mode 'x'.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
src = open(os.path.join(ROOT, 'Brownfield', 'S2B', 'X86Mv.lean'), encoding='utf-8').read()
old = 'BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int))'
new = 'BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k ≤ (Lu : Int))'
if src.count(old) != 2:
    print('mk_m2_x86_red: REFUSED, the hzc needle found %d times (expected 2)' % src.count(old), file=sys.stderr)
    sys.exit(2)
out = os.path.join(ROOT, 'attempts', 'X86MvMutZ.lean')
with open(out, 'x', encoding='utf-8') as f:
    f.write(src.replace(old, new))
print('wrote attempts/X86MvMutZ.lean (hzc weakened to k <= Lu at its 2 occurrences)')
