#!/usr/bin/env python3
"""cares_last_label_check.py: row 1130 (the non-author read of row 1123, L2): on the 5,471 names of tools/cares_native.py, the OLD
sentence of the bug set, "the writer accepts the name and its last label ends in an escaped dot", against the definition `endsEscL`
(tools/cares_rel_check.py, "the NAME ends on an escaped dot"), and whether c-ares 1.11.0's count is short on the names that only
the old sentence takes.
usage: python3 -I -B tools/cares_last_label_check.py        (any cwd; no machine code, no Lean; a second or two)

The old sentence as it is read here: scan the name from the left, a backslash and the byte behind it as one kept byte, an unescaped
'.' ends a label; ONE closing dot at the name's end ends the last label and opens none; the last label's last kept byte is an
escaped '.'. Control: the same reading with the closing dot NOT set aside (so the last label of `a\\..` is empty) has to give
`endsEscL`'s names and no other: it is the new sentence.
Exit 0 iff the old sentence takes every name of `endsEscL` and more, the count is short on none of the others, and the control is
`endsEscL` on every name.
LIMITS: the old sentence is prose and this is one reading of it; the names are the test's (up to 6 bytes over four values, and ten
long ones); `endsEscL`, `cntL` and `enc` are the tree's Python transcriptions of the Lean definitions, not the definitions."""
import os
import sys

sys.dont_write_bytecode = True
tools = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(os.path.dirname(tools), 's4'), tools]
sys.argv = [sys.argv[0], tools]                       # cares_enc_check.py reads the folder of the tools from there
import cares_native as CN  # noqa: E402
from cares_ran import enc  # noqa: E402
from cares_rel_check import endsEscL, cntL  # noqa: E402


def last_label_escaped_dot(n, closing=True):
    """the last kept byte of the last label is an escaped '.'; closing: one closing dot is set aside first"""
    n = list(n)
    kept, i = [], 0                                   # (byte, escaped) or None for an unescaped dot
    while i < len(n):
        if n[i] == 92 and i + 1 < len(n):
            kept.append((n[i + 1], True))
            i += 2
        elif n[i] == 46:
            kept.append(None)
            i += 1
        else:
            kept.append((n[i], False))
            i += 1
    if closing and kept and kept[-1] is None:
        kept.pop()
    return bool(kept) and kept[-1] == (46, True)


P = CN.names()
E = [enc(n) for n in P]
on = [i for i, n in enumerate(P) if endsEscL(n)]
old = [i for i, n in enumerate(P) if E[i][1] and last_label_escaped_dot(n)]
ctl = [i for i, n in enumerate(P) if E[i][1] and last_label_escaped_dot(n, closing=False)]
extra = [i for i in old if i not in set(on)]
missing = [i for i in on if i not in set(old)]
short = sum(cntL(P[i]) < len(E[i][0]) for i in extra)
short_on = sum(cntL(P[i]) < len(E[i][0]) for i in on)
print('names %d; `endsEscL` %d (the count short on %d of them); the old sentence %d; old and not `endsEscL` %d (the count short on %d of them), the first: %s; `endsEscL` and not old %d'
      % (len(P), len(on), short_on, len(old), len(extra), short, [bytes(P[i]).decode('latin-1') for i in extra[:4]], len(missing)))
print('control, the closing dot not set aside: %d names, `endsEscL` %d, differing on %d' % (len(ctl), len(on), len(set(ctl) ^ set(on))))
ok = len(P) == 5471 and not missing and len(extra) > 0 and short == 0 and short_on == len(on) and set(ctl) == set(on)
print('CARES-LAST-LABEL-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
