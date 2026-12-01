#!/usr/bin/env python3
"""check_t_sudo.py — row 542 (PREDICTIONS-T-SUDO TS1, TS3, TS6): the five G6a/G7/G8 fixtures under a given T, in all 16 runs.

usage: check_t_sudo.py PATH_TO_llvm2s1.py      (rc 0 every fixture as TS3 expects; 1 otherwise)
For each of probes/sudo/g6a_diff, g6a_wide, g7_ret, g8_null, g8_deref, in each of the 8 modes (poison, layer, nodefault) with
movechk off and on, it prints ACCEPTED with T's reference interpreter's result against C's value, or REJECTED with T's message.
The region is 16 i8 cells at cap 0, cell j holding (37 j + 11) mod 256; n runs over 0, 3, 5, 6, 9, 16. C's values are computed
here by each C source's own arithmetic:
  g6a_diff: q = 0; while n > 0: (q > 4 -> -1); cell q = 7; q++, n--; -> q   (and the cells it stored)
  g7_ret:   p + n  -> pair (bool true) n
  g8_null:  n > 5 -> NULL -> pair (bool false) 0; else p + n -> pair (bool true) n
g6a_wide must be REJECTED for 'region of i32', and g8_deref for 'load through a non-pointer'.
"""
import importlib.util
import itertools
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
pd = os.path.join(here, '..', 'probes', 'sudo')
H = {j: (37 * j + 11) % 256 for j in range(16)}
NS = (0, 3, 5, 6, 9, 16)


def g6a_diff(n):
    h, q = dict(H), 0
    while n > 0:
        if q > 4:
            return -1, h
        h[q] = 7
        q, n = q + 1, n - 1
    return q, h


def ptr(b, o):
    return ('pair', ('bool', b), ('int', o))


want = {
    'g6a_diff': {n: g6a_diff(n) for n in NS},
    'g7_ret': {n: (ptr(True, n), None) for n in NS},
    'g8_null': {n: (ptr(False, 0) if n > 5 else ptr(True, n), None) for n in NS},
}
refuse = {'g6a_wide': 'region of i32', 'g8_deref': 'load through a non-pointer'}


def value(v):
    """An int result as a Python int: ('int', k), or ('bits', w, u) read signed; any other value unchanged."""
    if v[0] == 'int':
        return v[1]
    if v[0] == 'bits':
        w, u = v[1], v[2]
        return u - (1 << w) if u >= 1 << (w - 1) else u
    return v


bad = 0
for nm in ('g6a_diff', 'g6a_wide', 'g7_ret', 'g8_null', 'g8_deref'):
    ll = open(os.path.join(pd, nm + '.O0.ll')).read()
    for movechk in (False, True):
        for mode in itertools.product((False, True), repeat=3):
            tag = '%s %s movechk=%s' % (nm, mode, movechk)
            try:
                prog = T.translate(ll, *mode, movechk=movechk)[0]
            except T.Reject as e:
                ok = nm in refuse and refuse[nm] in str(e)
                bad += 0 if ok else 1
                print('%s: REJECTED: %s %s' % (tag, e, 'AS EXPECTED' if ok else 'DIFFER'))
                continue
            if nm in refuse:
                bad += 1
                print('%s: ACCEPTED, but must be refused (%s) DIFFER' % (tag, refuse[nm]))
                continue
            for n in NS:
                r = T.interp(prog, {'n': n, 'p': ('cap', 0)}, {'H': dict(H), 'R': {0: 16}})
                w, wh = want[nm][n]
                ok = r[0] == 'done' and value(r[1]) == w and (wh is None or r[3]['H'] == wh)
                bad += 0 if ok else 1
                print('%s n=%d: %r (C: %r) %s' % (tag, n, r[:2] if r[0] == 'done' else r, w, 'AGREE' if ok else 'DIFFER'))
print('check_t_sudo: %d DIFFER' % bad)
sys.exit(1 if bad else 0)
