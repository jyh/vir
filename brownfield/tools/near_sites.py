#!/usr/bin/env python3
"""near_sites.py BROWNFIELD_DIR [LOG] : the predicted error sites of attempts/NearReds.lean (row 1157), derived from the file, and facts of the two modules for the pin.

N1, N2, N4: the last line `  omega` of the namespace, column 2.
N3: the `omega` of `(Or.inl (by omega))` in S2BNearN3.
N5: the line `  rw [e1, e2]`, at its first rule `e1` (a rewrite that does not find its pattern is reported at the rule: bf-106, bf-1088 and
    bf-1148 each show one at the column of a rule).   N6: the line `  exact S3.codeAt_head (S3.codeAt_right hc)`, column 2 (the tactic).
R1: the first `omega` of `have k1 := b6 i (by omega) (by omega)` in S2BNearR1.
R2: the line `  exact called2.ret`, column 2 (the tactic).   R3: the line `  exact a2`, column 2.
R4: two sites in S2BNearR4: the first `omega` behind `hK (cntL nm) `, and the `omega` of `a7 (cntL nm) (by omega)`.
R5: the line `  exact Brownfield.BackOnce.halt_stop _ _`, column 2.
With LOG: the error lines of the log in both of Lean's orders, and whether they are exactly the twelve sites; rc 1 if they are not.
LIMITS: "exactly the twelve sites: True" rests on the error lines of LOG and on its EXIT line (exactly one, and it reads 1; a second pair of eyes asked for it): not on the log's
file hash against the reds file that is read here, and not on the kind of an error. A column is counted in characters of the line, which is
Lean's count only while the line has no character outside the Basic Multilingual Plane (asserted). The columns of N1, N2, N4, N6, R2, R3
and R5 are the constant 2. N5's column is where the rule `e1` begins: read from the toolchain's `withRWRulesSeq` and three old logs, not measured
on this text."""
import hashlib
import os
import re
import sys

bf = sys.argv[1]
red = os.path.join(bf, 'attempts', 'NearReds.lean')
L = open(red, encoding='utf-8').read().split('\n')
SP = ['N1', 'N2', 'N3', 'N4', 'N5', 'N6', 'R1', 'R2', 'R3', 'R4', 'R5']
ns = {}
cur = None
for n, ln in enumerate(L, 1):
    assert all(ord(c) < 0x10000 for c in ln), n
    m = re.match(r'namespace (\S+)', ln)
    if m:
        cur = m.group(1)
    if ln.startswith('end '):
        cur = None
    if cur:
        ns.setdefault(cur, []).append((n, ln))
assert sorted(ns) == sorted('Brownfield.S2BNear' + k for k in SP), sorted(ns)


def one(space, pred):
    r = [(n, ln) for n, ln in ns['Brownfield.S2BNear' + space] if pred(ln)]
    assert len(r) == 1, (space, r)
    return r[0]


def last(space, text):
    r = [(n, ln) for n, ln in ns['Brownfield.S2BNear' + space] if ln == text]
    assert r, (space, text)
    return r[-1]


def col(ln, after, k=0):
    """the column of the `omega` of the k-th `(by omega)` behind the text `after`"""
    j = ln.index(after) + len(after)
    for _ in range(k + 1):
        j = ln.index('(by omega)', j) + 1
    return j + len('by ')


S = []
for sp in ('N1', 'N2'):
    S.append((last(sp, '  omega')[0], 2))
n, ln = one('N3', lambda l: '(Or.inl (by omega))' in l)
S.append((n, col(ln, '(Or.inl ')))
S.append((last('N4', '  omega')[0], 2))
n, ln = one('N5', lambda l: l == '  rw [e1, e2]')
S.append((n, ln.index('[e1,') + 1))
S.append((one('N6', lambda l: l == '  exact S3.codeAt_head (S3.codeAt_right hc)')[0], 2))
K1 = 'have k1 := b6 i '
n, ln = one('R1', lambda l: K1 in l)
S.append((n, col(ln, K1)))
S.append((one('R2', lambda l: l == '  exact called2.ret')[0], 2))
S.append((one('R3', lambda l: l == '  exact a2')[0], 2))
F4 = 'hK (cntL nm) '
n, ln = one('R4', lambda l: F4 in l)
S.append((n, col(ln, F4)))
A7 = 'a7 (cntL nm) '
n, ln = one('R4', lambda l: A7 in l)
S.append((n, col(ln, A7)))
S.append((one('R5', lambda l: l == '  exact Brownfield.BackOnce.halt_stop _ _')[0], 2))
assert len(S) == 12 and len(set(S)) == 12
print('sites: N1 %d:%d  N2 %d:%d  N3 %d:%d  N4 %d:%d  N5 %d:%d  N6 %d:%d  R1 %d:%d  R2 %d:%d  R3 %d:%d  R4 %d:%d %d:%d  R5 %d:%d' % tuple(x for s in S for x in s))
print('reds: %d lines, sha256/16 %s' % (len(L) - 1, hashlib.sha256(open(red, 'rb').read()).hexdigest()[:16]))
for name in ('CallerNear', 'OneRunNear'):
    M = open(os.path.join(bf, 'Brownfield', 'S2B', name + '.lean'), encoding='utf-8').read()
    print('%s: %d lines, sha256/16 %s, #print axioms %d, theorem %d, def %d, example %d' % (
        name, M.count('\n'), hashlib.sha256(M.encode()).hexdigest()[:16], len(re.findall(r'(?m)^#print axioms ', M)),
        len(re.findall(r'(?m)^theorem ', M)), len(re.findall(r'(?m)^def ', M)), len(re.findall(r'(?m)^example ', M))))
if len(sys.argv) > 2:
    t = open(sys.argv[2], encoding='utf-8', errors='replace').read()
    a = re.findall(r'(?m)^\s*error: \S*NearReds\.lean:([0-9]+):([0-9]+):', t)
    b = re.findall(r'NearReds\.lean:([0-9]+):([0-9]+): error', t)
    got = sorted((int(x), int(y)) for x, y in a + b)
    allerr = len(re.findall(r':[0-9]+:[0-9]+: error(\([^)]*\))?:', t)) + len(re.findall(r'(?m)^\s*error: .*:[0-9]+:[0-9]+:', t))
    exits = re.findall(r'saltbuild EXIT=[0-9]+', t)
    ok = got == sorted(S) and allerr == 12 and exits == ['saltbuild EXIT=1']
    print('log: errors at %s; all errors in both orders %d; %s; exactly the twelve sites: %s' % (
        got, allerr, (re.findall(r'saltbuild EXIT=[0-9]+', t) or ['NO EXIT LINE'])[-1], ok))
    sys.exit(0 if ok else 1)
