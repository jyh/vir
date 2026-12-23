#!/usr/bin/env python3
"""check_binders_same.py — STATUS-vir row 803: two theorems have the SAME binders, verbatim, so every closed application of the
first discharges the second's hypotheses. The binder block is the text between `theorem NAME` and the line beginning
`    ∀ a σ' w, Steps₂` (the shape both x86 compositions and their per-program instances use). Prints IDENTICAL or DIFFERS, the
conclusions' differing lines, and a planted control (one binder appended to B's copy) that must read DIFFERS.
rc 0 iff IDENTICAL and the control DIFFERS.
usage: python3 -I tools/check_binders_same.py FILE_A NAME_A FILE_B NAME_B"""
import difflib
import sys

fa, na, fb, nb = sys.argv[1:5]
STOP = "    ∀ a σ' w, Steps₂"


def split(path, name):
    t = open(path, encoding='utf-8').read()
    key = 'theorem ' + name + ' '
    assert t.count(key) == 1, (path, name, t.count(key))
    a = t.index(key)
    b = t.index(STOP, a)
    c = t.index(':= by', b)
    return t[a + len(key):b], t[b:c]


ab, ac = split(fa, na)
bb, bc = split(fb, nb)
ctl = bb.rstrip() + ' (hX : True)\n'
print('BINDERS %s vs %s: %s (%d chars)' % (na, nb, 'IDENTICAL' if ab == bb else 'DIFFERS', len(ab)))
print('CONTROL (one binder planted):', 'DIFFERS' if ctl != ab else 'IDENTICAL')
print('CONCLUSION, the lines that differ (A -> B):')
for l in difflib.unified_diff(ac.splitlines(), bc.splitlines(), lineterm='', n=0):
    if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---'):
        print('  ' + l)
sys.exit(0 if ab == bb and ctl != ab else 1)
