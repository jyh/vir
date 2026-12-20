#!/usr/bin/env python3
"""footprint_guard_all_real_test.py [GUARD] — STATUS-vir row 1011: footprint_guard_all.py against REAL processes, not fakes.

Why: in every build of row 1009 the guard watched 0 processes. Its reading tool, `footprint -p`, does not return on this box
(a live `sleep` was unread after 25 s and 55 s), and footprint_guard_all_test.sh cannot see that: its `footprint` is a fake.
Here every child is a real process: the real interpreter (Python.app's binary, so no launcher re-executes it) started with
argv[0] = /fake/toolchain/bin/lean, so `ps` shows a lean, and its working directory is a scratch ROOT (or beside it).

Hermetic for signals: `ps` on the guard's PATH is a filter over /bin/ps that lists ONLY this test's children (a pid file the
test writes after each child is ready), so the guard, or a mutant of it, can signal no other process of the box.

Three children, one guard run (limit 0.2 GB, call bound 3 s):
  PEAK     below ROOT: maps 300 MB, touches every page, unmaps it, then lives 1.0 s. Listed only AFTER the unmap, so its
           footprint when the guard can first see it is a few MB and only the lifetime maximum holds the peak.
           PASS: a `MAX x GB Probe-peak.lean` line with x >= 0.27, and no STOPPED line for it (its footprint now is far under
           the limit: a process is stopped for what it holds, not for what it once held).
  STOP     below ROOT: maps and touches 300 MB and keeps them, lives 60 s.
           PASS: `STOPPED pid=<it> Probe-stop.lean`, the child ends by SIGTERM (returncode -15) within 10 s of the last child
           being listed, and the guard exits 5.
  OUTSIDE  in a sibling of ROOT, not below it: as STOP.
           PASS: no STOPPED line for it, and it is still alive when the EXIT line is written.
Then `saltbuild EXIT=0` is appended to the log; the guard must end within 15 s (else FAIL hang, stopped by pid).
Exit 0 iff all three arms pass; 1 otherwise; 2 if the test cannot build its subject (REFUSED, never a pass).

PREDICTIONS, pinned before footprint_guard_all.py is changed (row 1011):
  HEAD's guard (8cba8200, reads `footprint -p`): PEAK FAIL (no MAX line: every read is cut at the call bound), STOP FAIL
    (not stopped), OUTSIDE PASS; exit 1.
  The changed guard (reads proc_pid_rusage through phys_footprint.read; MAX is the lifetime maximum; stops on the current
    footprint; polls every 0.5 s): PEAK, STOP, OUTSIDE PASS; exit 0.
  Mutants of the changed guard, each on a copy:
    M1 MAX from the current footprint (ri_phys_footprint), not the lifetime maximum: PEAK FAIL only.
    M2 stops on the lifetime maximum instead of the current footprint: PEAK FAIL only (Probe-peak.lean is stopped).
    M3 the working-directory filter dropped (every lean is inside): OUTSIDE FAIL only.
NOT TESTED: the poll interval. A process that lives less than one round (the poll plus its calls) can still be missed; with
a 3 s poll a 1 s child is seen about one time in three, so no mutant of the interval reds deterministically here."""
import os
import shutil
import subprocess
import sys
import tempfile
import time

MB = 300
LIMIT_GB = 0.2
FAKE = '/fake/toolchain/bin/lean'
here = os.path.dirname(os.path.abspath(__file__))
guard = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(here, 'footprint_guard_all.py')
real_python = os.path.join(sys.prefix, 'Resources/Python.app/Contents/MacOS/Python')

PEAK_CODE = ('import mmap, time\nb = mmap.mmap(-1, %d * 1048576)\nfor i in range(0, len(b), 4096): b[i] = 1\n'
             'b.close()\nprint("ready", flush=True)\ntime.sleep(1.0)\n' % MB)
HOLD_CODE = ('import mmap, time\nb = mmap.mmap(-1, %d * 1048576)\nfor i in range(0, len(b), 4096): b[i] = 1\n'
             'print("ready", flush=True)\ntime.sleep(60)\n' % MB)


def spawn(code, cwd, name):
    return subprocess.Popen([FAKE, '-I', '-c', code, name], executable=real_python, cwd=cwd,
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)


def main():
    if not os.path.exists(real_python):
        print(f'REFUSED: no interpreter binary at {real_python} (the test needs one that keeps argv[0])')
        return 2
    scratch = os.path.realpath(tempfile.mkdtemp(prefix='fga-real-'))
    root, outside, bindir = (os.path.join(scratch, d) for d in ('root', 'outside', 'bin'))
    for d in (os.path.join(root, 'a'), os.path.join(root, 'b'), outside, bindir):
        os.makedirs(d)
    pids_file, log, out_file = (os.path.join(scratch, f) for f in ('pids', 'build.log', 'guard.out'))
    open(pids_file, 'w').close()
    open(log, 'w').close()
    with open(os.path.join(bindir, 'ps'), 'w') as f:
        f.write('#!/bin/sh\n/bin/ps "$@" | awk -v f=\'%s\' \'BEGIN { while ((getline l < f) > 0) a[l] = 1 } ($1 in a)\'\n' % pids_file)
    os.chmod(os.path.join(bindir, 'ps'), 0o755)
    env = dict(os.environ, PATH=bindir + ':' + os.environ.get('PATH', ''), FOOTPRINT_GUARD_CALL_TIMEOUT='3')
    kids, fails = {}, []
    gout = open(out_file, 'w')
    g = subprocess.Popen([sys.executable, '-I', '-B', guard, str(LIMIT_GB), log, root], stdout=gout, stderr=subprocess.STDOUT, env=env)
    try:
        for arm, code, cwd in (('OUTSIDE', HOLD_CODE, outside), ('STOP', HOLD_CODE, os.path.join(root, 'b')),
                               ('PEAK', PEAK_CODE, os.path.join(root, 'a'))):
            p = spawn(code, cwd, f'Probe-{arm.lower()}.lean')
            if p.stdout.readline().strip() != 'ready':
                print(f'REFUSED: the {arm} child did not start')
                return 2
            cmd = subprocess.run(['/bin/ps', '-o', 'command=', '-p', str(p.pid)], capture_output=True, text=True).stdout.strip()
            if not cmd.startswith(FAKE + ' '):
                print(f'REFUSED: ps shows the {arm} child as {cmd[:80]!r}, not as {FAKE}')
                return 2
            kids[arm] = p
            listed = time.time()
            with open(pids_file, 'a') as f:
                f.write(f'{p.pid}\n')
        t = listed
        while time.time() - t < 10 and kids['STOP'].poll() is None:
            time.sleep(0.2)
        kids['PEAK'].wait(timeout=10)
        outside_alive = kids['OUTSIDE'].poll() is None
        with open(log, 'a') as f:
            f.write('saltbuild EXIT=0\n')
        try:
            grc = g.wait(timeout=15)
        except subprocess.TimeoutExpired:
            g.kill()
            g.wait()
            grc = None
            fails.append('HANG: the guard was still running 15 s after the EXIT line (stopped by pid)')
        gout.close()
        text = open(out_file).read()
        print('--- guard output ---')
        print(text.rstrip())
        print('--- arms ---')
        lines = text.splitlines()

        def stopped(arm):
            return any(l.startswith(f'STOPPED pid={kids[arm].pid} ') for l in lines)

        peak_max = [float(l.split()[1]) for l in lines if l.startswith('MAX ') and l.endswith(' Probe-peak.lean')]
        ok = bool(peak_max) and peak_max[0] >= 0.27 and not stopped('PEAK')
        print(f'{"PASS" if ok else "FAIL"} PEAK: MAX {peak_max[0] if peak_max else "absent"} GB for a child that touched {MB} MB '
              f'and unmapped it before it was listed; stopped: {stopped("PEAK")}')
        rc_stop = kids['STOP'].poll()
        ok2 = stopped('STOP') and rc_stop == -15 and grc == 5
        print(f'{"PASS" if ok2 else "FAIL"} STOP: STOPPED line {stopped("STOP")}, child returncode {rc_stop}, guard exit {grc}')
        ok3 = not stopped('OUTSIDE') and outside_alive
        print(f'{"PASS" if ok3 else "FAIL"} OUTSIDE: stopped {stopped("OUTSIDE")}, alive at the EXIT line {outside_alive}')
        for f in fails:
            print('FAIL', f)
        n = sum((ok, ok2, ok3))
        print(f'RESULT {n}/3 arms pass' + ('' if not fails else f', {len(fails)} other failure(s)'))
        return 0 if n == 3 and not fails else 1
    finally:
        for p in kids.values():
            if p.poll() is None:
                p.kill()
                p.wait()
        if g.poll() is None:
            g.kill()
            g.wait()
        shutil.rmtree(scratch, ignore_errors=True)


if __name__ == '__main__':
    sys.exit(main())
