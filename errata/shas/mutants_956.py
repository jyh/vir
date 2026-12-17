#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 956): row 955's ten (mutants_955.py) and two for the CHECK class and the KNOWN cite
count, run the same way; each must be killed and fail exactly its pinned arms. Row 957 widened M11's pin by A18-A19 and R1
(each needs a CHECK row) and M12's by K5 (a count above the finding); mutants_957.py runs these twelve and six more. Row
958 widened M11's pin by A20 (its CHECK row reads MARKED). Row 962 widened M11's pin by A22 (the same). Row 964 widened
M11's pin by A23 (the sweep's CHECK units read MARKED)."""
import sys

from mutants_955 import MUTANTS, main

MUTANTS_956 = MUTANTS + [
    ('M11-no-check', "    return 'CHECK' if foreign else 'MARKED'", "    return 'MARKED'",
     {'A15-shared-mark.md', 'K3-check-unlabelled', 'A18-local-after.md', 'A19-local-before.md',
      'R1-run-check-unlabelled', 'A20-tie.md', 'A22-near-tie.md', 'A23-sweep'}),
    ('M12-count-ignored', "        elif k[1] != n[(r[1], r[3])]:", "        elif False:", {'K2-count-short', 'K5-count-over'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_956))
