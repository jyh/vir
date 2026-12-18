#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 958): row 957's eighteen (mutants_957.py) and one for the tie a non-author read of
#154 found unpinned, run the same way; each must be killed and fail exactly its pinned arms. Row 959 widened M19's pin by
A21 (the first token takes the later mark, and the second stands between); mutants_959.py runs these nineteen and one more.
Row 964 widened M19's pin by A23 (on each tie in the sweep, the mark after decides)."""
import sys

from mutants_955 import main
from mutants_957 import MUTANTS_957

MUTANTS_958 = MUTANTS_957 + [
    ('M19-tie-to-later-mark', "        if best is None or near[0] < best[0]:",
     "        if best is None or near[0] <= best[0]:", {'A20-tie.md', 'A21-tie-reverse.md', 'A23-sweep'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_958))
