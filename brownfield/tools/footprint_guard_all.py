#!/usr/bin/env python3
"""footprint_guard_all.py LIMIT_GB LOG [ROOT]: watch EVERY lean process of a build by its physical footprint, and stop one that passes the limit (TERM, by pid).

tools/footprint_guard.sh follows one process, the first whose command line holds its needle, and ends when there is none for a moment. A build of many files runs a lean for each, and may
first build an import again that its needle does not name: on 2026-12-19 (bf-1115) such an import reached 53 GB on a 64 GB box with that guard on.
- A process is watched when the first word of its command line is a path that ends in /lean, or `lean`, and its working directory is ROOT or below it (default: this file's project).
- It ends when LOG has a line with `saltbuild EXIT=`, never because no lean runs at the moment. A process whose footprint cannot be read three times in a row is named UNREADABLE.
Output: a MAX line for the largest peaks at the end, a STOPPED line for each process stopped, then `rounds N, longest round X s` and `watched N processes, stopped S`.
If no process was read, an UNMEASURED line comes first: "watched 0" is no reading of a small footprint. Exit 0, or 5 if one was stopped, or 4 if ROOT is no directory.
Row 1008 (bf-1225, tools/footprint_guard_all_test.sh): every call of ps and lsof is bounded (FOOTPRINT_GUARD_CALL_TIMEOUT seconds, default 10). A call that does
not return in time reads as nothing: a cwd so read is asked again on the next round.
Row 1011 (tools/footprint_guard_all_real_test.py, real processes): the footprint is read by one system call, proc_pid_rusage through tools/phys_footprint.py, never
by `footprint -p`, which on this box (2026-12-19) did not return on a live process, so in every build of row 1009 this guard read nothing. MAX is the process's
LIFETIME maximum of its physical footprint (one read of a live process gives its peak so far); a process is STOPPED on its CURRENT footprint (what it holds, not
what it once held). The poll is FOOTPRINT_GUARD_POLL_S seconds (default 0.5; it was 3).
LIMITS: a process that starts and ends between two rounds (the poll plus its calls) is never read; a peak reached after a process's last read is not seen; a
process of another user reads UNREADABLE (the call needs the same user)."""
import os
import re
import signal
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import phys_footprint  # noqa: E402  (beside this file; -I leaves the script's directory off sys.path)

limit, log = float(sys.argv[1]), sys.argv[2]
root = os.path.realpath(sys.argv[3] if len(sys.argv) > 3 else os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if not os.path.isdir(root):
    print(f'REFUSED: {root} is no directory')
    sys.exit(4)
GiB = 1024 ** 3
inside, most, name, bad, stopped = {}, {}, {}, {}, 0
rounds, longest = 0, 0.0


call_timeout = float(os.environ.get('FOOTPRINT_GUARD_CALL_TIMEOUT', '10'))
poll = float(os.environ.get('FOOTPRINT_GUARD_POLL_S', '0.5'))


def out(*a):
    try:
        return subprocess.run(a, capture_output=True, text=True, timeout=call_timeout).stdout
    except subprocess.TimeoutExpired:
        return ''


while True:
    ended = os.path.exists(log) and 'saltbuild EXIT=' in open(log, encoding='utf-8', errors='replace').read()[-4000:]
    if ended:
        break
    t0 = time.time()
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
        got, _err = phys_footprint.read(int(pid))
        if got is None:
            bad[pid] = bad.get(pid, 0) + 1
            if bad[pid] == 3:
                print(f'UNREADABLE pid={pid} {name[pid]}', flush=True)
            continue
        bad[pid] = 0
        _resident, now, peak = (x / GiB for x in got)
        most[pid] = max(peak, most.get(pid, 0))
        if now > limit:
            os.kill(int(pid), signal.SIGTERM)
            stopped += 1
            print(f'STOPPED pid={pid} {name[pid]} at {now:.1f} GB (limit {limit} GB)', flush=True)
            inside[pid] = False
    rounds += 1
    longest = max(longest, time.time() - t0)
    time.sleep(poll)
if not most:
    print(f'UNMEASURED: no lean process below {root} was read in {rounds} rounds (a process shorter than a round is missed)')
for pid in sorted(most, key=most.get, reverse=True)[:6]:
    print(f'MAX {most[pid]:.2f} GB {name[pid]}')
print(f'rounds {rounds}, longest round {longest:.2f} s, poll {poll} s')
print(f'watched {len(most)} processes, stopped {stopped}')
sys.exit(5 if stopped else 0)
