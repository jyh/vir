#!/usr/bin/env python3
"""sudo_d6_witness.py — row 548 (PREDICTIONS-SUDO-D6-INTAKE DI4): the D6 terms on two-argument witnesses in T's interpreter.

usage: sudo_d6_witness.py PATH_TO_llvm2s1.py
from at cap 0, user_args at cap Lf (zeros), as two allocs place them. Each witness: (name, from's cells, k, Lu = size).
  V1  the pinned DI4 witness: `\\` NUL `x` NUL, k = 2, size = 4 (the caller's sizing for two arguments of length 1)
  V2  the same two arguments followed by `AAAA` NUL in from's region (more of sudo's contiguous memory), k = 2, size = 4
  V3  a control: `a` NUL `b` NUL, k = 2, size = 4
Prints, for p1 and p2, the outcome (done with user_args, or stuck and where) and the step.
"""
import importlib.util
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object-SUDO')
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)

W = [('V1', [92, 0, 120, 0], 2, 4),
     ('V2', [92, 0, 120, 0, 65, 65, 65, 65, 0], 2, 4),
     ('V3', [97, 0, 98, 0], 2, 4)]
for f in ('unescape_packed', 'unescape_packed_fixed'):
    prog = T.translate(open(os.path.join(obj, f + '.O0.ll')).read(), poison=False, layer=True, nodefault=True, movechk=True)[0]
    for name, fb, k, lu in W:
        lf = len(fb)
        H = {j: fb[j] for j in range(lf)}
        H.update({lf + j: 0 for j in range(lu)})
        r = T.interp(prog, {'user_args': ('cap', lf), 'size': lu, 'from': ('cap', 0), 'k': k}, {'H': H, 'R': {0: lf, lf: lu}})
        if r[0] == 'done':
            ua = [r[3]['H'][lf + j] for j in range(lu)]
            print('%s %s (Lf=%d, k=%d, size=%d): done %r at step %d, user_args=%r' % (f, name, lf, k, lu, r[1], r[2], ua))
        elif r[0] == 'stuck':
            print('%s %s (Lf=%d, k=%d, size=%d): stuck (%s) at step %d' % (f, name, lf, k, lu, r[1], r[2]))
        else:
            print('%s %s: %r' % (f, name, r))
