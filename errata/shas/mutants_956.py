#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 956): row 955's ten (mutants_955.py) and two for the CHECK class and the KNOWN cite
count, run the same way; each must be killed and fail exactly its pinned arms."""
import sys

from mutants_955 import MUTANTS, main

MUTANTS_956 = MUTANTS + [
    ('M11-no-check', "    return 'CHECK' if foreign else 'MARKED'", "    return 'MARKED'",
     {'A15-shared-mark.md', 'K3-check-unlabelled'}),
    ('M12-count-ignored', "        elif k[1] != n[(r[1], r[3])]:", "        elif False:", {'K2-count-short'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_956))
