#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 962): row 959's twenty (mutants_959.py) and two for the near tie a non-author read
of #156 found unpinned, run the same way; each must be killed and fail exactly its pinned arms.

Run: `python3 errata/shas/mutants_962.py`, with or without `-I`. This file puts its own directory on the import path before
it imports, because `-I` drops it. Of the older entry files, mutants_955.py imports no sibling and runs either way;
mutants_956.py to mutants_958.py import the file before them and run only without `-I`; mutants_959.py runs either way.
Row 964 widened M21's and M22's pins by A23 (each moves every near tie in the sweep to a tie, which the mark before
decides); mutants_964.py runs these twenty-two and four more."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from mutants_955 import main  # noqa: E402
from mutants_959 import MUTANTS_959  # noqa: E402

MUTANTS_962 = MUTANTS_959 + [
    ('M21-after-distance-plus-one', "            near = (ks - m.end(), (m.end(), ke))",
     "            near = (ks - m.end() + 1, (m.end(), ke))", {'A22-near-tie.md', 'A23-sweep'}),
    ('M22-before-distance-minus-one', "near = (m.start() - ke, (ks, m.start()))",
     "near = (m.start() - ke - 1, (ks, m.start()))", {'A22-near-tie.md', 'A23-sweep'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_962))
