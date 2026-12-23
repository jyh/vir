#!/usr/bin/env python3
"""mk_unesc_d6v2_reds.py — row 548 D6 value DV2 (PREDICTIONS-SUDO-D6-VALUE-2 DX5): write the two mutants of
Brownfield/GreenUnescD6V2.lean into attempts/. Each changed line is named by its number and its old text (refused if the old text is
not there); an output file that exists is refused.
usage: mk_unesc_d6v2_reds.py
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(here, '..', 'Brownfield', 'GreenUnescD6V2.lean')
MUTANTS = {
    # DX5 (a): the success arm's user_args without put_last's overwrite (S with its trailing space, no NUL)
    'UnescD6V2MutA.lean': [
        (34, '  if S.length ≤ D then put ua (S.dropLast ++ [0]) fu else put ua (S.take D) fu',
             '  if S.length ≤ D then put ua S fu else put ua (S.take D) fu')],
    # DX5 (b): the claim's result split moved to |S| < D
    'UnescD6V2MutB.lean': [
        (32, 'def vOfP (S : List Nat) (D : Nat) : Atom₂ := if S.length ≤ D then vT else vF',
             'def vOfP (S : List Nat) (D : Nat) : Atom₂ := if S.length < D then vT else vF')],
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
