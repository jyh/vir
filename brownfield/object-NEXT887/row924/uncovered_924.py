#!/usr/bin/env python3
"""uncovered_924.py — STATUS-vir row 924 (RESULTS-CHAIN-LOGS-924): the logs in logs/ that lie in NO declared chain's span, as
runs, read from tools/chain_logs.py's CHAINS and the directory's own names (bf-N.log, zero-padded under 100). A span is declared,
so this counts what no chain was ASKED to read, not what no file cites.

usage (from brownfield/): python3 -I object-NEXT887/row924/uncovered_924.py [--chains K]
  --chains K (row 926, PREDICTIONS-CHAIN-LOGS-926 Add. 1): the first K declared spans only; run_924.sh passes 26, the chains
  declared when it was written. Absent, every declared chain."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), 'tools'))
sys.dont_write_bytecode = True
import chain_logs as C  # noqa: E402

K = None
if sys.argv[1:2] == ['--chains']:
    if len(sys.argv) != 3 or not sys.argv[2].isdigit() or not 1 <= int(sys.argv[2]) <= len(C.CHAINS):
        print('uncovered_924: --chains takes one K in 1..%d' % len(C.CHAINS))
        sys.exit(2)
    K = int(sys.argv[2])
elif sys.argv[1:]:
    print('usage: uncovered_924.py [--chains K]')
    sys.exit(2)
CHAINS = C.CHAINS[:K]
have = sorted(int(m.group(1)) for m in (re.match(r'bf-(\d+)\.log$', x) for x in os.listdir(C.LOGS)) if m)
cov = set()
for _, (a, b), _ in CHAINS:
    cov.update(range(a, b + 1))
out = [n for n in have if n not in cov]
print('uncovered_924: %d chains; logs %d (bf-%d..bf-%d); in a declared span %d; in none %d: %s' % (
    len(CHAINS), len(have), have[0], have[-1], len(have) - len(out), len(out), C.runs(out)))
