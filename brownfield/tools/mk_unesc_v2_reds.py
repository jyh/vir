#!/usr/bin/env python3
"""mk_unesc_v2_reds.py — row 546 stage V2: write the two mutants of Brownfield/GreenUnescV2.lean into attempts/.
Each changed line is named by its number and its old text (refused if the old text is not there).
usage: mk_unesc_v2_reds.py
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(here, '..', 'Brownfield', 'GreenUnescV2.lean')
COND = 'if A.length < D then'
MUTANTS = {
    # R13: the success value without the trailing NUL (one line, the spec)
    'UnescV2MutR13.lean': [
        (22, '  if A.length < D then put ua (A ++ [0]) fu else put ua (A.take D) fu',
             '  if A.length < D then put ua A fu else put ua (A.take D) fu')],
    # R14: the case split moved to U <= D, in the spec AND the proof's by_cases (three lines)
    'UnescV2MutR14.lean': [
        (20, 'def vOf (A : List Nat) (D : Nat) : Atom₂ := if A.length < D then vT else vF',
             'def vOf (A : List Nat) (D : Nat) : Atom₂ := if A.length ≤ D then vT else vF'),
        (22, '  if A.length < D then put ua (A ++ [0]) fu else put ua (A.take D) fu',
             '  if A.length ≤ D then put ua (A ++ [0]) fu else put ua (A.take D) fu'),
        (104, '  by_cases hUD : (allU fr ff L).length < (BitVec.ofInt 64 size).toNat',
              '  by_cases hUD : (allU fr ff L).length ≤ (BitVec.ofInt 64 size).toNat')],
}
lines = open(src).read().split('\n')
for name, edits in MUTANTS.items():
    out = list(lines)
    for n, old, new in edits:
        if out[n - 1] != old:
            sys.exit('%s: line %d is not the expected text' % (name, n))
        out[n - 1] = new
    open(os.path.join(here, '..', 'attempts', name), 'w').write('\n'.join(out))
    print('%s: lines %s changed' % (name, [e[0] for e in edits]))
