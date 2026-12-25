#!/usr/bin/env python3
"""mk_unesc_d6_reds.py — row 548 D6 safety (PREDICTIONS-SUDO-D6-SAFE SD5): write the three mutants of Brownfield/GreenUnescD6.lean
into attempts/. Each changed line is named by its number and its old text (refused if the old text is not there).
The names R6-R8 are SD5's as pinned; they are not stage 3's R6-R8 (attempts/RefuteUnescRed.lean).
usage: mk_unesc_d6_reds.py
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(here, '..', 'Brownfield', 'GreenUnescD6.lean')
MUTANTS = {
    # R6: hsz cleared before block 12's copy (stage 1's R1, transplanted)
    'UnescD6MutR6.lean': [
        (132, '    refine goD 12 rfl rfl rfl ?_; vrunV FatD_subst',
              '    clear hsz; refine goD 12 rfl rfl rfl ?_; vrunV FatD_subst')],
    # R7: block 17 without the outer conjunct's fact 1 <= t (the k = 0 shape)
    'UnescD6MutR7.lean': [
        (101, '  by_cases ht1 : t = 1',
              '  clear h1; by_cases ht1 : t = 1')],
    # R8: the inner loop without its zero witness's bound z < Lf, so o < Lf is not derivable (stage 1's R3, transplanted)
    'UnescD6MutR8.lean': [
        (153, '    have hoL : o < Lf := by omega',
              '    clear hzL')],
}
lines = open(src).read().split('\n')
for name, edits in MUTANTS.items():
    out = list(lines)
    for n, old, new in edits:
        if out[n - 1] != old:
            sys.exit('%s: line %d is not the expected text' % (name, n))
        out[n - 1] = new
    open(os.path.join(here, '..', 'attempts', name), 'x').write('\n'.join(out))
    print('%s: lines %s changed' % (name, [e[0] for e in edits]))
