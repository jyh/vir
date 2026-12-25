#!/usr/bin/env python3
"""sudo_stage3_steps.py — row 543 stage 3 (refutations by TLRefute's route): each witness run's outcome and STEP in T's reference
interpreter, so the kernel runs' fuel bounds can be pinned BEFORE any Lean, as TLRefute's header did (plant_R1 stuck at 585, 700 set).

usage: sudo_stage3_steps.py PATH_TO_llvm2s1.py
For p1, p2, m1, m2 (object-SUDO/unescape_one{,_fixed,_m1,_m2}.O0.ll) in `--layer --no-default --movechk`, the four witnesses of
main_sudo.c (parsed from it, never typed), with from at cap 0 (Lf cells) and user_args at cap Lf (Lu cells, zero), as two allocs in
that order would place them. Prints: file, witness, outcome (done or stuck and why), and the step.
"""
import importlib.util
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object-SUDO')
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)


def c_bytes(lit):
    out, i = [], 0
    while i < len(lit):
        if lit[i] == '\\':
            if lit[i + 1] not in '\\0':
                raise SystemExit('escape not handled')
            out.append(92 if lit[i + 1] == '\\' else 0)
            i += 2
        else:
            out.append(ord(lit[i]))
            i += 1
    return out


src = open(os.path.join(obj, 'main_sudo.c')).read()
W = {m.group(1): (c_bytes(m.group(2)), int(m.group(3)), int(m.group(4)))
     for m in re.finditer(r'\{"(W\d)", "((?:[^"\\]|\\.)*)", (\d+), (\d+)\}', src)}
for f in ('unescape_one', 'unescape_one_fixed', 'unescape_one_m1', 'unescape_one_m2'):
    prog = T.translate(open(os.path.join(obj, f + '.O0.ll')).read(), poison=False, layer=True, nodefault=True, movechk=True)[0]
    for w in ('W0', 'W1', 'W2', 'W3'):
        bs, lf, lu = W[w]
        H = {j: bs[j] for j in range(lf)}
        H.update({lf + j: 0 for j in range(lu)})
        r = T.interp(prog, {'user_args': ('cap', lf), 'size': lu, 'from': ('cap', 0)}, {'H': H, 'R': {0: lf, lf: lu}})
        if r[0] == 'stuck':
            print('%s %s: stuck (%s) at step %d' % (f, w, r[1], r[2]))
        elif r[0] == 'done':
            print('%s %s: done %r at step %d' % (f, w, r[1], r[2]))
        else:
            print('%s %s: %r' % (f, w, r))
