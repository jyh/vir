#!/usr/bin/env python3
"""mk_m2_statics_red.py — STATUS-vir row 600 stage 2 (PREDICTIONS-M2-STATICS MS5): write attempts/StaticsMvMutL.lean, the red.

A copy of Brownfield/S2B/StaticsMv.lean with ONE change: mv_link's cap list is reversed ([cap ua, cap fr] for [cap fr, cap ua]).
The needle is taken from mv_link's own statement line, which must occur exactly once. Writes with mode 'x'.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
src = open(os.path.join(ROOT, 'Brownfield', 'S2B', 'StaticsMv.lean'), encoding='utf-8').read()
old = '    raiseT (lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyM size))) = MV.eMv\' ua size fr := rfl'
new = '    raiseT (lowerT (instL 0 [.const (.cap ua), .const (.cap fr)] (eTyM size))) = MV.eMv\' ua size fr := rfl'
if src.count(old) != 1:
    print('mk_m2_statics_red: REFUSED, mv_link line found %d times' % src.count(old), file=sys.stderr)
    sys.exit(2)
out = os.path.join(ROOT, 'attempts', 'StaticsMvMutL.lean')
with open(out, 'x', encoding='utf-8') as f:
    f.write(src.replace(old, new))
print('wrote attempts/StaticsMvMutL.lean (one line changed: mv_link caps reversed)')
