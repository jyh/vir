#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 971): row 966's thirty-nine (mutants_966.py) and one more, run the same way; each must be
killed and fail exactly its pinned arms. M40 counts the mark that holds the token at distance 20, where M35 counts it at 2: the
dated note on RESULTS-SHAS-964.md says the change fails A27 at both, and a non-author read of #165 (its NOTE F2) found no run at 20.

Run: `python3 errata/shas/mutants_971.py`, with or without `-I`. This file puts its own directory on the import path before
it imports, because `-I` drops it."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from mutants_955 import main  # noqa: E402
from mutants_966 import MUTANTS_966  # noqa: E402

MUTANTS_971 = MUTANTS_966 + [
    ('M40-holding-mark-at-20', "            near = (0, (m.start(), m.start()))",
     "            near = (20, (m.start(), m.start()))",
     {'A27-holding-mark'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_971))
