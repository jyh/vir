#!/usr/bin/env python3
"""mk_unesc_d6v1_reds.py — row 548 D6 value DV1 (PREDICTIONS-SUDO-D6-VALUE-1 DW5): write the two mutants of
Brownfield/GreenUnescD6V1.lean into attempts/. Each changed line is named by its number and its old text (refused if the old text is
not there); an output file that exists is refused.
usage: mk_unesc_d6v1_reds.py
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(here, '..', 'Brownfield', 'GreenUnescD6V1.lean')
MUTANTS = {
    # DW5 (a): R dropped from the copy's next-trip hypothesis H10o
    'UnescD6V1MutA.lean': [
        (83, '      have H10o : P ++ (byt fr ff o :: (unesc (bsR fr ff z (o + 1)) ++ R)) = S →',
             '      have H10o : P ++ (byt fr ff o :: unesc (bsR fr ff z (o + 1))) = S →')],
    # DW5 (b): the from[1] = 0 case closed without NoZr
    'UnescD6V1MutB.lean': [
        (138, '            · exact absurd hz1 (hnz (o + 1) (by omega) h)',
              '            · exact absurd h (by omega)')],
}
lines = open(src, encoding='utf-8').read().split('\n')
for name, edits in MUTANTS.items():
    out = list(lines)
    for n, old, new in edits:
        if out[n - 1] != old:
            sys.exit('%s: line %d is not the expected text' % (name, n))
        out[n - 1] = new
    open(os.path.join(here, '..', 'attempts', name), 'x', encoding='utf-8').write('\n'.join(out))
    print('%s: lines %s changed' % (name, [e[0] for e in edits]))
