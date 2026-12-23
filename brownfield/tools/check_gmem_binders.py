#!/usr/bin/env python3
"""check_gmem_binders.py — STATUS-vir row 800 (PREDICTIONS-COMPOSE-MEM-T CM3): G_mem (Brownfield/S2B/ComposeMemT.lean,
`compile_x86_mem`) has G's binders (Brownfield/S2B/X86Gen.lean, `compile_x86_noovf`) VERBATIM, and its conclusion differs from
G's only by the added conjuncts. So every closed application of G discharges G_mem's hypotheses too.
Prints IDENTICAL or DIFFERS for the binders, and the conclusion's differing lines. A planted control (one binder changed in a
copy) must read DIFFERS. rc 0 iff the binders are IDENTICAL and the control DIFFERS.
usage: python3 -I tools/check_gmem_binders.py BROWNFIELD_DIR"""
import difflib
import os
import sys

bf = sys.argv[1]
g = open(os.path.join(bf, 'Brownfield', 'S2B', 'X86Gen.lean'), encoding='utf-8').read()
m = open(os.path.join(bf, 'Brownfield', 'S2B', 'ComposeMemT.lean'), encoding='utf-8').read()
STOP = "    ∀ a σ' w, Steps₂"


def split(t, name):
    a = t.index('theorem ' + name + ' ')
    b = t.index(STOP, a)
    c = t.index(':= by', b)
    return t[a + len('theorem ' + name):b], t[b:c]


gb, gc = split(g, 'compile_x86_noovf')
mb, mc = split(m, 'compile_x86_mem')
ctl = mb.replace('(hP : NoFaultP vs e σ)', '(hP : NoFaultP vs e σ) (hX : True)', 1)
assert ctl != mb, 'the control did not plant'
ok = gb == mb
print('BINDERS:', 'IDENTICAL' if ok else 'DIFFERS', '(%d chars)' % len(gb))
print('CONTROL (one binder planted):', 'DIFFERS' if ctl != gb else 'IDENTICAL')
print('CONCLUSION, the lines that differ (G -> G_mem):')
for l in difflib.unified_diff(gc.splitlines(), mc.splitlines(), lineterm='', n=0):
    if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---'):
        print('  ' + l)
sys.exit(0 if ok and ctl != gb else 1)
