#!/usr/bin/env python3
"""mk_m2_value2_reds.py — STATUS-vir row 607 (PREDICTIONS-M2-VALUE-2 MW5): write the two one-line mutants into attempts/, each a
copy of its source at the green with ONE line changed or deleted. Each line is named by its number and its old text, and the
script refuses (rc 1) if the old text is not there. Opens its outputs with 'x' (refuses an existing file).
usage: python3 -I tools/mk_m2_value2_reds.py      (any cwd; paths are taken from this file's location)
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
lean = os.path.join(here, '..', 'Brownfield')
att = os.path.join(here, '..', 'attempts')
CV2 = os.path.join(lean, 'GreenUnescM2CvV2.lean')
X86 = os.path.join(lean, 'S2B', 'X86MvV.lean')
MUTANTS = {
    # (p) the port's boundary: the cap-var claim's hU weakened to U <= Lu
    'UnescM2CvVMutP.lean': (CV2, [
        (66, '    (hU : ((allU fr ff L).length : Int) + 1 ≤ Lu) :',
             '    (hU : ((allU fr ff L).length : Int) ≤ Lu) :')]),
    # (x) the value rewrite deleted (sum_copy's SX6 form): None deletes the line
    'X86MvVMutX.lean': (X86, [
        (79, '  rw [(mv_value_typed ua fr size Lu Lf fu ff L hL0 hLL hLz hLn hU σ σf hP hd hw a w σ\' hs hwv).1] at h', None)]),
}
for name, (src, edits) in MUTANTS.items():
    out = open(src, encoding='utf-8').read().split('\n')
    for n, old, new in edits:
        if out[n - 1] != old:
            sys.exit('%s: line %d is not the expected text' % (name, n))
    for n, old, new in sorted(edits, reverse=True):
        if new is None:
            del out[n - 1]
        else:
            out[n - 1] = new
    with open(os.path.join(att, name), 'x', encoding='utf-8') as f:
        f.write('\n'.join(out))
    print('%s: from %s, lines %s %s' % (name, os.path.basename(src), [e[0] for e in edits],
                                       'deleted' if all(e[2] is None for e in edits) else 'changed'))
