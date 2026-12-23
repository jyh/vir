#!/usr/bin/env python3
"""mk_unesc_m2v_reds.py — STATUS-vir row 607 (PREDICTIONS-M2-VALUE-1 MV8): write the three one-line mutants of m2's L2 value into
attempts/, each a copy of its source file at the green with ONE line changed. Each changed line is named by its number and its old
text, and the script refuses (rc 1) if the old text is not there. Writes nothing else.
usage: python3 -I tools/mk_unesc_m2v_reds.py      (any cwd; paths are taken from this file's location)
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
lean = os.path.join(here, '..', 'Brownfield')
att = os.path.join(here, '..', 'attempts')
V1 = os.path.join(lean, 'GreenUnescM2V1.lean')
V2 = os.path.join(lean, 'GreenUnescM2V2.lean')
MUTANTS = {
    # (a) the boundary: the claim's hU weakened to U <= Lu (the loop's need), so the default's t < Lu is not derivable
    'UnescM2VMutA.lean': (V2, [
        (69, '    (hU : ((allU fr ff L).length : Int) + 1 ≤ Lu) :',
             '    (hU : ((allU fr ff L).length : Int) ≤ Lu) :')]),
    # (b) the store bound: w8V's t < Lu weakened to t <= Lu (block 8's store at ua + t)
    'UnescM2VMutB.lean': (V1, [
        (38, 'theorem w8V (sz sa : BitVec 64) (t o : Int) (P : List Nat) (hP : (P.length : Int) = t) (h0 : 0 ≤ t) (ht : t < Lu)',
             'theorem w8V (sz sa : BitVec 64) (t o : Int) (P : List Nat) (hP : (P.length : Int) = t) (h0 : 0 ≤ t) (ht : t ≤ Lu)')]),
    # (c) the NUL: the claim's post without its trailing 0 (line 71, the claim; line 99, the corollary's, is NOT changed)
    'UnescM2VMutC.lean': (V2, [
        (71, '      (PostV fr ua Lf Lu ff vT (put ua (allU fr ff L ++ [0]) fu)) := by',
             '      (PostV fr ua Lf Lu ff vT (put ua (allU fr ff L) fu)) := by')]),
}
for name, (src, edits) in MUTANTS.items():
    out = open(src, encoding='utf-8').read().split('\n')
    for n, old, new in edits:
        if out[n - 1] != old:
            sys.exit('%s: line %d is not the expected text' % (name, n))
        out[n - 1] = new
    with open(os.path.join(att, name), 'x', encoding='utf-8') as f:
        f.write('\n'.join(out))
    print('%s: from %s, lines %s changed' % (name, os.path.basename(src), [e[0] for e in edits]))
