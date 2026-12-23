#!/usr/bin/env python3
"""check_t_adler.py — row 531 (PREDICTIONS-T-ADLER TA1): the three construct fixtures under a given T.

usage: check_t_adler.py PATH_TO_llvm2s1.py      (rc 0 every fixture accepted and right; 1 otherwise)
For each of probes/adler/c1_move, c2_null, c3_nuw (clang -O0 by the object's CMD.txt), it prints ACCEPTED or REJECTED with T's
message, and for an accepted one the reference interpreter's result on fixed inputs against the value C gives (computed here
from the same bytes, by the C source's own arithmetic). Run on T at 2e88ea1 it must print three REJECTED lines (the red); on the
row-531 T, three ACCEPTED lines whose values agree.
"""
import importlib.util
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
pd = os.path.join(here, '..', 'probes', 'adler')
H = {j: (37 * j + 11) % 256 for j in range(16)}
store = {'H': dict(H), 'R': {0: 16}}
cases = {
    'c1_move': [({'p': ('cap', 0), 'n': n}, sum(H[j] for j in range(max(n, 0)))) for n in (0, 1, 5, 16)],
    'c2_null': [({'p': ('cap', 0)}, H[0])],
    'c3_nuw': [({'p': ('cap', 0), 'i': i}, H[i]) for i in (0, 3, 15)],
}
bad = 0
for f, runs in cases.items():
    ll = open(os.path.join(pd, f + '.O0.ll')).read()
    try:
        prog = T.translate(ll)[0]
    except T.Reject as e:
        print('%s: REJECTED: %s' % (f, e))
        bad += 1
        continue
    for args, want in runs:
        r = T.interp(prog, args, {'H': dict(store['H']), 'R': dict(store['R'])})
        ok = r[0] == 'done' and r[1] == ('int', want)
        bad += 0 if ok else 1
        print('%s: ACCEPTED; %s -> %r (C: %d) %s' % (f, {k: v for k, v in args.items() if k != 'p'}, r[:2], want,
                                                    'AGREE' if ok else 'DIFFER'))
sys.exit(1 if bad else 0)
