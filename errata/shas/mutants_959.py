#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 959): row 958's nineteen (mutants_958.py) and one for the reverse tie a non-author
read of #155 found unpinned, run the same way; each must be killed and fail exactly its pinned arms.

Run: `python3 errata/shas/mutants_959.py`, with or without `-I`. This file puts its own directory on the import path before
it imports, because `-I` drops it and each mutants file imports the one before; the older entry files (mutants_955.py to
mutants_958.py) run only without `-I`."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from mutants_955 import main  # noqa: E402
from mutants_958 import MUTANTS_958  # noqa: E402

MUTANTS_959 = MUTANTS_958 + [
    ('M20-tie-joins-regions', "        if best is None or near[0] < best[0]:\n            best = near",
     "        if best is not None and near[0] == best[0]:\n"
     "            best = (near[0], (min(best[1][0], near[1][0]), max(best[1][1], near[1][1])))\n"
     "        elif best is None or near[0] < best[0]:\n            best = near", {'A21-tie-reverse.md'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_959))
