#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 966): row 964's twenty-eight (mutants_964.py) and eight more, run the same way; each
must be killed and fail exactly its pinned arms. A non-author read of #161 (its NOTE F3) found changes outside A23's sweep
that pass the whole selftest. M29 to M31 move the window's edge after the token (100, 199, 201) and M32 the edge before it
(81). M33 lets the later of two marks after the token decide, and M34 the farther of two marks before it. M35 counts the
mark that holds the token at distance 2; at distance 1 it changes no class, because a tie goes to the mark read first. M36
drops `LOCAL` from the marks, which M1 leaves in.

Run: `python3 errata/shas/mutants_966.py`, with or without `-I`. This file puts its own directory on the import path before
it imports, because `-I` drops it."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from mutants_955 import main  # noqa: E402
from mutants_964 import MUTANTS_964  # noqa: E402

WIN, CMP = "MARKWIN = (80, 200)", "        if best is None or near[0] < best[0]:"
MUTANTS_966 = MUTANTS_964 + [
    ('M29-window-after-100', WIN, "MARKWIN = (80, 100)", {'A24-window-edges'}),
    ('M30-window-after-199', WIN, "MARKWIN = (80, 199)", {'A24-window-edges'}),
    ('M31-window-after-201', WIN, "MARKWIN = (80, 201)", {'A24-window-edges'}),
    ('M32-window-before-81', WIN, "MARKWIN = (81, 200)", {'A24-window-edges'}),
    ('M33-later-of-two-after', CMP,
     "        if best is None or near[0] < best[0] or (ks >= m.end() and best[1][0] == m.end()):", {'A25-two-after'}),
    ('M34-farther-of-two-before', CMP,
     "        if best is None or (near[0] < best[0] and not (ke <= m.start() and best[1][1] == m.start())):",
     {'A26-two-before'}),
    ('M35-holding-mark-at-2', "            near = (0, (m.start(), m.start()))",
     "            near = (2, (m.start(), m.start()))",
     {'A27-holding-mark'}),
    ('M36-no-capital-local', r"|\blocal `?[0-9a-f]{7,40})|\bLOCAL\b')", r"|\blocal `?[0-9a-f]{7,40})')",
     {'A23-sweep', 'A24-window-edges', 'A25-two-after', 'A26-two-before'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_966))
