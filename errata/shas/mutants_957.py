#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 957): row 956's twelve (mutants_956.py) and six for the arms a non-author read of
#153 found missing, run the same way; each must be killed and fail exactly its pinned arms. Row 958 widened M16's pin by
A20 (the first token takes the far mark, and the second stands between); mutants_958.py runs these eighteen and one more.
Row 959 widened M16's pin by A21 (the second token takes the far mark, and the first stands between). Row 962 widened M16's
pin by A22 (the first token takes the far mark and reads MARKED; the second takes the far mark too, the first stands
between, and it reads CHECK). Row 964 widened M14's pin by A23 (where the sweep's `local <sha>` mark before decides, its
own sha leaves the region and the unit reads MARKED) and M16's by A23 (off a tie, every unit takes the far mark).
Row 966 widened M16's pin by A25, A26 and A27 (each unit takes the far mark, and the second token is in its region)."""
import sys

from mutants_955 import main
from mutants_956 import MUTANTS_956

MUTANTS_957 = MUTANTS_956 + [
    ('M13-after-mark-excluded', "            near = (ks - m.end(), (m.end(), ke))",
     "            near = (ks - m.end(), (m.end(), ks))", {'A18-local-after.md'}),
    ('M14-before-mark-excluded', "near = (m.start() - ke, (ks, m.start()))", "near = (m.start() - ke, (ke, m.start()))",
     {'A19-local-before.md', 'A23-sweep'}),
    ('M15-count-above-passes', "        elif k[1] != n[(r[1], r[3])]:", "        elif k[1] < n[(r[1], r[3])]:",
     {'K5-count-over'}),
    ('M16-farthest-mark', "        if best is None or near[0] < best[0]:", "        if best is None or near[0] > best[0]:",
     {'A17-two-marks.md', 'A20-tie.md', 'A21-tie-reverse.md', 'A22-near-tie.md', 'A23-sweep', 'A25-two-after',
      'A26-two-before', 'A27-holding-mark'}),
    ('M17-run-rc-zero', "    return 1 if sum(unknown.values()) else 0", "    return 0", {'R1-run-check-unlabelled'}),
    ('M18-cites-isdigit', "re.fullmatch(r'[0-9]+', p[3])", "p[3].isdigit()", {'K6-count-superscript'}),
]

if __name__ == '__main__':
    sys.exit(main(MUTANTS_957))
