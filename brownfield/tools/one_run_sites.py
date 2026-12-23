#!/usr/bin/env python3
"""one_run_sites.py BROWNFIELD_DIR [LOG] : the predicted error sites of attempts/OneRunReds.lean (row 1151), derived from the file, and facts of the module for the pin.

R1: the first `omega` of `have k1 := b6 i (by omega) (by omega)` in namespace S2BOneR1.
R2: the line `  exact called2.ret` in S2BOneR2, column 2 (the tactic).
R3: the line `  exact a2` in S2BOneR3, column 2 (the tactic).
R4: two sites in S2BOneR4: the first `omega` behind `hK (cntL nm) ` (the frame of `cntL nm` cells is not known to have a cell), and the `omega` of `a7 (cntL nm) (by omega)`.
With LOG: the error lines of the log in both of Lean's orders, and whether they are exactly the five sites.
LIMITS: "exactly the five sites: True" rests on the error lines of LOG alone: not on its EXIT line (printed, not tested), not on the log's
file hash against the reds file that is read here, and not on the kind of an error. The columns of R2 and R3 are the constant 2."""
import hashlib
import os
import re
import sys

bf = sys.argv[1]
red = os.path.join(bf, 'attempts', 'OneRunReds.lean')
mod = os.path.join(bf, 'Brownfield', 'S2B', 'OneRun.lean')
L = open(red, encoding='utf-8').read().split('\n')
ns = {}
cur = None
for n, ln in enumerate(L, 1):
    m = re.match(r'namespace (\S+)', ln)
    if m:
        cur = m.group(1)
    if ln.startswith('end '):
        cur = None
    if cur:
        ns.setdefault(cur, []).append((n, ln))
assert sorted(ns) == ['Brownfield.S2BOneR%d' % k for k in (1, 2, 3, 4)], sorted(ns)


def one(space, pred):
    r = [(n, ln) for n, ln in ns['Brownfield.S2BOne' + space] if pred(ln)]
    assert len(r) == 1, (space, r)
    return r[0]


def col(ln, after, k=0):
    """the column of the `omega` of the k-th `(by omega)` behind the text `after`"""
    j = ln.index(after) + len(after)
    for _ in range(k + 1):
        j = ln.index('(by omega)', j) + 1
    return j + len('by ')


K1 = 'have k1 := b6 i '
n, ln = one('R1', lambda l: K1 in l)
s1 = (n, col(ln, K1))
n, ln = one('R2', lambda l: l == '  exact called2.ret')
s2 = (n, 2)
n, ln = one('R3', lambda l: l == '  exact a2')
s3 = (n, 2)
F4 = 'hK (cntL nm) '
n, ln = one('R4', lambda l: F4 in l)
s4 = (n, col(ln, F4))
A7 = 'a7 (cntL nm) '
n, ln = one('R4', lambda l: A7 in l)
s5 = (n, col(ln, A7))
S = [s1, s2, s3, s4, s5]
print('R1 site %d:%d  R2 site %d:%d  R3 site %d:%d  R4 sites %d:%d %d:%d' % tuple(x for s in S for x in s))
print('reds: %d lines, sha256/16 %s' % (len(L) - 1, hashlib.sha256(open(red, 'rb').read()).hexdigest()[:16]))
M = open(mod, encoding='utf-8').read()
print('module: %d lines, sha256/16 %s, #print axioms %d, theorem %d, def %d' % (
    M.count('\n'), hashlib.sha256(M.encode()).hexdigest()[:16], len(re.findall(r'(?m)^#print axioms ', M)),
    len(re.findall(r'(?m)^theorem ', M)), len(re.findall(r'(?m)^def ', M))))
if len(sys.argv) > 2:
    t = open(sys.argv[2], encoding='utf-8', errors='replace').read()
    a = re.findall(r'(?m)^error: \S*OneRunReds\.lean:([0-9]+):([0-9]+):', t)
    b = re.findall(r'OneRunReds\.lean:([0-9]+):([0-9]+): error', t)
    got = sorted((int(x), int(y)) for x, y in a + b)
    allerr = len(re.findall(r':[0-9]+:[0-9]+: error(\([^)]*\))?:', t)) + len(re.findall(r'(?m)^error: .*:[0-9]+:[0-9]+:', t))
    print('log: errors at %s; all errors in both orders %d; %s; exactly the five sites: %s' % (
        got, allerr, (re.findall(r'saltbuild EXIT=[0-9]+', t) or ['NO EXIT LINE'])[-1], got == sorted(S) and allerr == 5))
