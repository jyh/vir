#!/usr/bin/env python3
"""mk_unesc_v1_reds.py — row 546 stage V1: write the two one-line mutants of Brownfield/GreenUnescV1.lean into attempts/.
Each mutant changes exactly one line, named by its number and its old text (refused if the old text is not there).
usage: mk_unesc_v1_reds.py
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(here, '..', 'Brownfield', 'GreenUnescV1.lean')
MUTANTS = {
    'UnescVMutR11.lean': (28, '  | b :: c :: r => if b = 92 ∧ isSp c = false then c :: unesc r else b :: unesc (c :: r)',
                          '  | b :: c :: r => b :: unesc (c :: r)'),
    'UnescVMutR12.lean': (162, '    rw [put_snoc ua P fu (byt fr ff o) hP] at H',
                          '    rw [put_snoc ua P fu (byt fr ff o) (t := (P.length : Int)) rfl] at H'),
}
lines = open(src).read().split('\n')
for name, (n, old, new) in MUTANTS.items():
    if lines[n - 1] != old:
        sys.exit('%s: line %d is not the expected text' % (name, n))
    out = list(lines)
    out[n - 1] = new
    open(os.path.join(here, '..', 'attempts', name), 'w').write('\n'.join(out))
    print('%s: line %d changed' % (name, n))
