#!/usr/bin/env python3
"""footprint_guard_all.py LIMIT_GB LOG [ROOT]: watch EVERY lean process of a build by its physical footprint, and stop one that passes the limit (TERM, by pid).

tools/footprint_guard.sh follows one process, the first whose command line holds its needle, and ends when there is none for a moment. A build of many files runs a lean for each, and may
first build an import again that its needle does not name: on 2026-12-19 (bf-1115) such an import reached 53 GB on a 64 GB box with that guard on.
- A process is watched when the first word of its command line is a path that ends in /lean, or `lean`, and its working directory is ROOT or below it (default: this file's project).
- It ends when LOG has a line with `saltbuild EXIT=`, never because no lean runs at the moment. A process whose footprint cannot be read three times in a row is named UNREADABLE.
Output: the largest footprint of each process at the end, a STOPPED line for each one stopped. Exit 0, or 5 if one was stopped, or 4 if ROOT is no directory.
Row 1008 (bf-1225, tools/footprint_guard_all_test.sh): every call of ps, lsof and footprint is bounded (FOOTPRINT_GUARD_CALL_TIMEOUT seconds, default 10). A call
that does not return in time reads as nothing: a footprint so read counts toward UNREADABLE, and a cwd so read is asked again on the next round. Without the
bound, one `footprint -p` on a lean that had just ended did not return for 10 minutes, and the guard read nothing and never reached the EXIT line."""
import os
import re
import signal
import subprocess
import sys
import time

limit, log = float(sys.argv[1]), sys.argv[2]
root = os.path.realpath(sys.argv[3] if len(sys.argv) > 3 else os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if not os.path.isdir(root):
    print(f'REFUSED: {root} is no directory')
    sys.exit(4)
GB = {'KB': 1 / 1048576, 'MB': 1 / 1024, 'GB': 1.0}
inside, most, name, bad, stopped = {}, {}, {}, {}, 0


call_timeout = float(os.environ.get('FOOTPRINT_GUARD_CALL_TIMEOUT', '10'))


def out(*a):
    try:
        return subprocess.run(a, capture_output=True, text=True, timeout=call_timeout).stdout
    except subprocess.TimeoutExpired:
        return ''


while True:
    ended = os.path.exists(log) and 'saltbuild EXIT=' in open(log, encoding='utf-8', errors='replace').read()[-4000:]
    if ended:
        break
    for line in out('ps', '-axo', 'pid=,command=').splitlines():
        pid, _, cmd = line.strip().partition(' ')
        w = cmd.split()
        if not w or not (w[0] == 'lean' or w[0].endswith('/lean')):
            continue
        if pid not in inside:
            d = re.search(r'^n(.*)$', out('lsof', '-a', '-p', pid, '-d', 'cwd', '-Fn'), re.M)
            if not d:
                continue
            inside[pid] = (os.path.realpath(d.group(1)) + '/').startswith(root + '/')
            name[pid] = next((os.path.basename(x) for x in w[1:] if x.endswith('.lean')), '?')
        if not inside[pid]:
            continue
        m = re.search(r'Footprint: ([0-9.]+) ([KMG]B)', out('footprint', '-p', pid))
        if not m:
            bad[pid] = bad.get(pid, 0) + 1
            if bad[pid] == 3:
                print(f'UNREADABLE pid={pid} {name[pid]}', flush=True)
            continue
        bad[pid] = 0
        g = float(m.group(1)) * GB[m.group(2)]
        most[pid] = max(g, most.get(pid, 0))
        if g > limit:
            os.kill(int(pid), signal.SIGTERM)
            stopped += 1
            print(f'STOPPED pid={pid} {name[pid]} at {g:.1f} GB (limit {limit} GB)', flush=True)
            inside[pid] = False
    time.sleep(3)
for pid in sorted(most, key=most.get, reverse=True)[:6]:
    print(f'MAX {most[pid]:.2f} GB {name[pid]}')
print(f'watched {len(most)} processes, stopped {stopped}')
sys.exit(5 if stopped else 0)
