#!/usr/bin/env python3
"""chain_logs_at.py — STATUS-vir row 929 (PREDICTIONS-CHAIN-LOGS-929): run tools/chain_logs.py as if only its FIRST K chains
were declared, so a stored run made when K chains existed regenerates after more are appended.

usage: python3 -I -B tools/chain_logs_at.py K [chain_logs arguments...]     (any cwd)

`--chains K` alone does not pin a run: it bounds the REPORTED chains and OWNED BY, but `--late` reads its spans (LIMIT, the
no-span test) and checks LATE over EVERY declared chain (row 928), so appending a chain over a cited number moves a stored
`--late` run. This truncates chain_logs.CHAINS to its first K in place before main() reads it, and keeps only the LATE entries
naming one of those K chains; then it calls chain_logs.main with the remaining arguments. K outside 1..len(CHAINS) is
REFUSED (rc 5), and so is everything chain_logs refuses. chain_logs.py itself is not edited.
LIMITS: a LATE entry added later for one of the first K chains is read as it stands now, so it moves a run pinned here; the
stage files are read as they stand now (an edit to one moves every run, pinned or not).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import chain_logs as C  # noqa: E402


def pin(k):
    """truncate the declared chains to the first k; keep the LATE entries naming one of them"""
    del C.CHAINS[k:]
    titles = set(t for t, _, _ in C.CHAINS)
    for t in [t for t in C.LATE if t not in titles]:
        del C.LATE[t]


def main(argv):
    if len(argv) < 2 or not argv[1].isdigit() or not 1 <= int(argv[1]) <= len(C.CHAINS):
        print('REFUSED: chain_logs_at.py takes K in 1..%d first (usage: chain_logs_at.py K [chain_logs arguments])'
              % len(C.CHAINS))
        return 5
    pin(int(argv[1]))
    try:
        return C.main(['chain_logs.py'] + argv[2:])
    except C.Refuse as e:
        print('REFUSED: %s' % e)
        return 5


if __name__ == '__main__':
    sys.exit(main(sys.argv))
