#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 964): row 962's twenty-two (mutants_962.py), four scales and two shrinks of A23's
own sweep, run the same way; each must be killed and fail exactly its pinned arms. A non-author read of #160 (its NOTE F2)
showed that the distances are bounded, so one arm can pin every scale that changes a class; A23, the sweep, is that arm.
M23 and M24 are row 963's two scales: the distance after times 21/20, and both distances halved (here in the comparison).
M25 scales the distance after by 75/74, which changes the decision at one pair only, and M26 the distance before by
76/75. Each rounds down. M27 and M28 change the selftest, not the rule: M27 cuts the sweep's distance after to 79 and M28
skips its ties, and A23 must see that it reached fewer pairs than the window holds (a non-author read of #161, its LOW
F2).

Run: `python3 errata/shas/mutants_964.py`, with or without `-I`. This file puts its own directory on the import path before
it imports, because `-I` drops it."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from mutants_955 import main  # noqa: E402
from mutants_962 import MUTANTS_962  # noqa: E402

MUTANTS_964 = MUTANTS_962 + [
    ('M23-after-scale-21-20', "            near = (ks - m.end(), (m.end(), ke))",
     "            near = ((ks - m.end()) * 21 // 20, (m.end(), ke))", {'A23-sweep'}),
    ('M24-both-halved', "        if best is None or near[0] < best[0]:",
     "        if best is None or near[0] // 2 < best[0] // 2:", {'A23-sweep'}),
    ('M25-after-scale-75-74', "            near = (ks - m.end(), (m.end(), ke))",
     "            near = ((ks - m.end()) * 75 // 74, (m.end(), ke))", {'A23-sweep'}),
    ('M26-before-scale-76-75', "near = (m.start() - ke, (ks, m.start()))",
     "near = ((m.start() - ke) * 76 // 75, (ks, m.start()))", {'A23-sweep'}),
    ('M27-sweep-after-79', "            for a in range(1, 200 - len(mk_) + 1):",
     "            for a in range(1, 80):", {'A23-sweep'}),
    ('M28-sweep-skips-ties', "                if a >= room:",
     "                if a == b:\n                    continue\n                if a >= room:", {'A23-sweep'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_964))
