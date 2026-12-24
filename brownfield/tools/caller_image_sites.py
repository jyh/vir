#!/usr/bin/env python3
"""caller_image_sites.py BROWNFIELD_DIR [LOG] : the two predicted error sites of attempts/CallerImageReds.lean, derived from the file, and facts of the module for the pin.
R1: the last line of namespace S2BCImgR1 that is `  omega` (line, column 2). R2: the `omega` inside `(by omega)` on the `exact` line of count_in_img3U in S2BCImgR2.
With LOG: the error lines of the log in both of Lean's orders, and whether they are exactly the two sites."""
import hashlib
import os
import re
import sys

bf = sys.argv[1]
red = os.path.join(bf, 'attempts', 'CallerImageReds.lean')
mod = os.path.join(bf, 'Brownfield', 'S2B', 'CallerImage.lean')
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
r1 = [(n, ln) for n, ln in ns['Brownfield.S2BCImgR1'] if ln == '  omega']
assert len(r1) == 1, r1
r2 = [(n, ln) for n, ln in ns['Brownfield.S2BCImgR2'] if ln.startswith('  exact ') and '(by omega)' in ln]
assert len(r2) == 1, r2
s1 = (r1[0][0], 2)
s2 = (r2[0][0], r2[0][1].index('(by omega)') + len('(by '))
print('R1 site %d:%d  R2 site %d:%d' % (s1 + s2))
print('reds: %d lines, sha256/16 %s' % (len(L) - 1, hashlib.sha256(open(red, 'rb').read()).hexdigest()[:16]))
M = open(mod, encoding='utf-8').read()
print('module: %d lines, sha256/16 %s, #print axioms %d, theorem %d, def %d, example %d' % (
    M.count('\n'), hashlib.sha256(M.encode()).hexdigest()[:16], len(re.findall(r'(?m)^#print axioms ', M)),
    len(re.findall(r'(?m)^theorem ', M)), len(re.findall(r'(?m)^def ', M)), len(re.findall(r'(?m)^example ', M))))
if len(sys.argv) > 2:
    t = open(sys.argv[2], encoding='utf-8', errors='replace').read()
    a = re.findall(r'(?m)^error: \S*CallerImageReds\.lean:([0-9]+):([0-9]+):', t)
    b = re.findall(r'CallerImageReds\.lean:([0-9]+):([0-9]+): error', t)
    got = sorted((int(x), int(y)) for x, y in a + b)
    allerr = len(re.findall(r':[0-9]+:[0-9]+: error(\([^)]*\))?:', t)) + len(re.findall(r'(?m)^error: .*:[0-9]+:[0-9]+:', t))
    print('log: errors at %s; all errors in both orders %d; %s; exactly the two sites: %s' % (
        got, allerr, (re.findall(r'saltbuild EXIT=[0-9]+', t) or ['NO EXIT LINE'])[-1], got == sorted([s1, s2]) and allerr == 2))
