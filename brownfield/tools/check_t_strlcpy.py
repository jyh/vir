#!/usr/bin/env python3
"""check_t_strlcpy.py — row 535 (PREDICTIONS-T-STRLCPY SL1, SL2): the four C4/C5 fixtures under a given T, in all 8 modes.

usage: check_t_strlcpy.py PATH_TO_llvm2s1.py      (rc 0 every fixture as SL2 expects; 1 otherwise)
For each of probes/strlcpy/c4_copy, c5_diff, c5_cross, c5_wide (clang -O0 by the object's CMD), it prints ACCEPTED with the
reference interpreter's result against C's value, or REJECTED with T's message. C's values are computed here from the inputs by
the C source's own arithmetic over a 16-cell region whose cell j holds (37 j + 11) mod 256:
  c4_copy(p, n): p moves n times, q = p, p = q, return *q + *p  ->  2 * cell[n]                (n in 0, 3, 15)
  c5_diff(p, n): with cell 5 set to 0, p steps while n > 0 && *p; return p - q  ->  min(n, 5)  (n in 0, 3, 5, 9, 16)
c5_cross (two regions) and c5_wide (i32 cells) must be REJECTED, for 'two regions' and 'i32' respectively.
On T at f66750d every fixture is REJECTED (SL1's red); the messages are printed for SL1's score.
"""
import importlib.util
import itertools
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
pd = os.path.join(here, '..', 'probes', 'strlcpy')
H = {j: (37 * j + 11) % 256 for j in range(16)}
H5 = dict(H)
H5[5] = 0
runs = {
    'c4_copy': [({'n': n}, H, 2 * H[n]) for n in (0, 3, 15)],
    'c5_diff': [({'n': n}, H5, min(n, 5)) for n in (0, 3, 5, 9, 16)],
}
refuse = {'c5_cross': 'two regions', 'c5_wide': 'i32'}


def steps(h, k, n):
    """c5_mid's C value: p = base + k; q = p; p steps while n > 0 && *p; return p - q."""
    c = 0
    while c < n and h[k + c] != 0:
        c += 1
    return c


# ADDENDUM arm (RESULTS-T-STRLCPY Add. 1, after SL5's pinned mutant proved non-discriminating: strlcpy and c5_diff copy at offset
# 0, so C5's RIGHT operand was never nonzero): c5_mid copies q at offset k, so p - q differs from p's offset whenever k != 0.
runs['c5_mid'] = [({'k': k, 'n': n}, H5, steps(H5, k, n)) for k, n in ((0, 3), (2, 9), (6, 4), (7, 0))]
bad = 0
for nm in ('c4_copy', 'c5_diff', 'c5_cross', 'c5_wide', 'c5_mid'):
    ll = open(os.path.join(pd, nm + '.O0.ll')).read()
    for mode in itertools.product((False, True), repeat=3):
        try:
            prog = T.translate(ll, *mode)[0]
        except T.Reject as e:
            ok = nm in refuse and refuse[nm] in str(e)
            bad += 0 if ok else 1
            print('%s %s: REJECTED: %s %s' % (nm, mode, e, 'AS EXPECTED' if ok else 'DIFFER'))
            continue
        if nm in refuse:
            bad += 1
            print('%s %s: ACCEPTED, but must be refused (%s) DIFFER' % (nm, mode, refuse[nm]))
            continue
        for a, h, want in runs[nm]:
            args = dict(a, p=('cap', 0))
            if nm == 'c5_cross':
                args['q'] = ('cap', 16)
            r = T.interp(prog, args, {'H': dict(h), 'R': {0: 16}})
            ok = r[0] == 'done' and r[1][-1] == want
            bad += 0 if ok else 1
            print('%s %s %r: %r (C: %d) %s' % (nm, mode, a, r[:2], want, 'AGREE' if ok else 'DIFFER'))
print('check_t_strlcpy: %d DIFFER' % bad)
sys.exit(1 if bad else 0)
