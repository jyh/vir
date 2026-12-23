#!/usr/bin/env python3
"""STATUS-vir row 1028 (row 1027's read, F2): the ACCEPT-TOO-MUCH mutant of chkLet2's FAULT short-circuit, in row 1027's model.
MZ is the real checker with `negIdx2`'s test `c.toInt < 0` read as `c.toInt ≤ 0`: a let-block load at the constant 0, which runs on,
is taken for a FAULT leaf, and the rest of its path goes unchecked. MN (row 1027) made the checker stricter only; MZ makes it accept
too much, on kR, whose load is at index 0. Nothing in k2fault_model.py is changed: this script imports it and replaces its `neg`
(the model's negIdx2) for the MZ runs only, restoring it after. Prints kF's and kR's thresholds under the real checker and MZ, and
both verdict lists over every threshold and one less, for mk_k2_mz.py.
Usage (from brownfield/): python3 -I -B probes/steps2/k2fault_mz.py > probes/steps2/k2fault_mz.out"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
import k2fault_model as M

NEG = M.neg


def neg_le(v):
    """negIdx2 with `≤`: the one change"""
    return v != 'top' and v[0] == 'con' and v[1] <= 0


def run(var, f):
    M.neg = neg_le if var == 'MZ' else NEG
    try:
        return f('real')
    finally:
        M.neg = NEG


# the patch must reach the model: on a word known to be 0 the two tests differ, on -1 and on top they agree
assert NEG(('con', 0)) is False and neg_le(('con', 0)) is True and NEG(('con', -1)) and neg_le(('con', -1))
assert not NEG('top') and not neg_le('top')

for name, c in M.TERMS.items():
    th = {v: run(v, lambda r: M.threshold(r, c)) for v in ('real', 'MZ')}
    claims = sorted({x for t in th.values() for x in (t - 1, t)})
    lists = {v: run(v, lambda r: [M.chk(r, a, c, M.RHO0, False, 0) for a in claims]) for v in ('real', 'MZ')}
    print(f'{name}:')
    print('  thresholds:', ', '.join(f'{v} {th[v]}' for v in ('real', 'MZ')))
    print('  claims:', claims)
    for v in ('real', 'MZ'):
        print(f'  {v:4s}', ['T' if b else 'F' for b in lists[v]])
