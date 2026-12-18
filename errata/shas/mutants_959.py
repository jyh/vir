#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 959): row 958's nineteen (mutants_958.py) and one for the reverse tie a non-author
read of #155 found unpinned, run the same way; each must be killed and fail exactly its pinned arms.

Run: `python3 errata/shas/mutants_959.py`, with or without `-I`. This file puts its own directory on the import path before
it imports, because `-I` drops it. Of the older entry files, mutants_955.py imports no sibling and runs either way;
mutants_956.py to mutants_958.py import the file before them and run only without `-I`. (Corrected by row 962, after a
non-author read of #156, its LOW 1: until then this said all four run only without `-I`.) Row 962 runs these twenty and
two more (mutants_962.py). Row 964 widened M20's pin by A23 (on the sweep's 67 ties at 9 or more, the joined
region holds the second token)."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from mutants_955 import main  # noqa: E402
from mutants_958 import MUTANTS_958  # noqa: E402

MUTANTS_959 = MUTANTS_958 + [
    ('M20-tie-joins-regions', "        if best is None or near[0] < best[0]:\n            best = near",
     "        if best is not None and near[0] == best[0]:\n"
     "            best = (near[0], (min(best[1][0], near[1][0]), max(best[1][1], near[1][1])))\n"
     "        elif best is None or near[0] < best[0]:\n            best = near", {'A21-tie-reverse.md', 'A23-sweep'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_959))
