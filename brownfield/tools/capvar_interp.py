#!/usr/bin/env python3
"""capvar_interp.py — STATUS-vir row 564 (PREDICTIONS-T-CAPVAR TC4, its A18 half): T's interpreter gives the SAME outcome with and
without --cap-var on probes/movechk's fixtures (mc_out, mc_neg, mc_edge, mc_copy), in every mode (poison, layer, nodefault each off
and on) under movechk off, movechk on and movechk-join: the same outcome kind and the same done value or stuck reason.

usage: python3 -I tools/capvar_interp.py      (run from brownfield/; rc 0 iff every run agrees AND the control fires)
The input is A18's: p = cap 0 over 16 cells holding (37 j + 11) mod 256. The CONTROL: the same comparison against a run whose cap
argument points at a different region (cap 1, its 16 cells shifted by one) must DIFFER somewhere, so agreement is not vacuous.
"""
import itertools
import os
import sys
import importlib.util

spec = importlib.util.spec_from_file_location('T', os.path.join('tools', 'llvm2s1.py'))
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)

Hs = {j: (37 * j + 11) % 256 for j in range(16)}
pm = os.path.join('probes', 'movechk')
fix = sorted(f[:-6] for f in os.listdir(pm) if f.endswith('.O0.ll'))
runs = agree = rej = 0
bad = []
for nm in fix:
    ll = open(os.path.join(pm, nm + '.O0.ll')).read()
    for mode in itertools.product((False, True), repeat=3):
        for kw in ({}, {'movechk': True}, {'movechk_join': True}):
            try:
                p0 = T.translate(ll, *mode, **kw)[0]
            except T.Reject:
                rej += 1
                continue
            p1 = T.translate(ll, *mode, capvar=True, **kw)[0]
            r0 = T.interp(p0, {'p': ('cap', 0)}, {'H': dict(Hs), 'R': {0: 16}})
            r1 = T.interp(p1, {'p': ('cap', 0)}, {'H': dict(Hs), 'R': {0: 16}})
            runs += 1
            if r0[:2] == r1[:2]:
                agree += 1
            elif len(bad) < 5:
                bad.append((nm, mode, kw, r0[:2], r1[:2]))
print('fixtures: %s; %d runs compared, %d rejected by the default T (not compared)' % (', '.join(fix), runs, rej))
print('agree: %d of %d' % (agree, runs))
for b in bad:
    print('  DIFFER', b)
# the control: the capvar program run on a shifted region (cap 1) must differ from the default run on cap 0 somewhere
H2 = dict(Hs)
H2.update({100 + j: Hs[(j + 1) % 16] for j in range(16)})
diff = 0
for nm in fix:
    ll = open(os.path.join(pm, nm + '.O0.ll')).read()
    try:
        p0 = T.translate(ll, False, True, True)[0]
        p1 = T.translate(ll, False, True, True, capvar=True)[0]
    except T.Reject:
        continue
    r0 = T.interp(p0, {'p': ('cap', 0)}, {'H': dict(Hs), 'R': {0: 16}})
    r1 = T.interp(p1, {'p': ('cap', 100)}, {'H': H2, 'R': {0: 16, 100: 16}})
    diff += r0[:2] != r1[:2]
print('CONTROL (capvar run on a shifted region): %d of %d fixtures differ -> %s' % (diff, len(fix), 'FIRES' if diff else 'DID NOT FIRE'))
sys.exit(0 if (agree == runs and diff) else 1)
