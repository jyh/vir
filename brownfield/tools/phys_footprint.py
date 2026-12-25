#!/usr/bin/env python3
"""phys_footprint.py PID... | --selftest — STATUS-vir row 1011: a process's physical footprint by SYSCALL, not by `footprint -p`.
On this box (2026-12-19) `footprint -p` and `vmmap --summary` on a live `sleep` did not return within 25 s, so
footprint_guard_all.py read nothing in any build of row 1009. libproc's proc_pid_rusage (RUSAGE_INFO_V4) is one system call: it
returns at once, for a process of the same user, the resident size, the physical footprint and the LIFETIME MAXIMUM of the physical
footprint (ri_resident_size, ri_phys_footprint, ri_lifetime_max_phys_footprint), so one read while a process lives gives its peak so
far. Prints `PID resident_MB footprint_MB lifetime_max_MB`, or `PID UNREADABLE errno=N`. Exit 0 iff every pid was read.
--selftest: a child that touches 400 MB; its resident size must agree with `ps -o rss=` within 10 %, its footprint and lifetime
maximum must be at least 380 MB, and a pid that does not exist must read UNREADABLE. A wrong field offset fails it (the offsets of
the rusage_info_v4 fields are in FIELDS, from <sys/resource.h>)."""
import ctypes
import os
import subprocess
import sys
import time

RUSAGE_INFO_V4 = 4
# uint64 slots after ri_uuid[16], rusage_info_v4 in <sys/resource.h>:
FIELDS = dict(ri_resident_size=6, ri_phys_footprint=7, ri_lifetime_max_phys_footprint=28)
NSLOTS = 40   # v4 has 35 slots after the uuid; room to spare
_lib = ctypes.CDLL('/usr/lib/libproc.dylib', use_errno=True)


def read(pid):
    """(resident, footprint, lifetime_max) in bytes, or (None, errno)"""
    buf = (ctypes.c_uint8 * (16 + 8 * NSLOTS))()
    rc = _lib.proc_pid_rusage(ctypes.c_int(pid), ctypes.c_int(RUSAGE_INFO_V4), ctypes.byref(buf))
    if rc != 0:
        return None, ctypes.get_errno()
    slots = (ctypes.c_uint64 * NSLOTS).from_buffer(buf, 16)
    return tuple(slots[FIELDS[f]] for f in ('ri_resident_size', 'ri_phys_footprint', 'ri_lifetime_max_phys_footprint')), 0


def selftest():
    mb = 400
    child = subprocess.Popen([sys.executable, '-I', '-c',
                              f'import time\nb = bytearray({mb} * 1048576)\nfor i in range(0, len(b), 4096): b[i] = 1\n'
                              'print("ready", flush=True)\ntime.sleep(30)\n'], stdout=subprocess.PIPE, text=True)
    fails = []
    try:
        if child.stdout.readline().strip() != 'ready':
            fails.append('the child did not start')
        got, err = read(child.pid)
        rss_kb = int(subprocess.run(['ps', '-o', 'rss=', '-p', str(child.pid)], capture_output=True, text=True, timeout=20).stdout.strip())
        if got is None:
            fails.append(f'the child read UNREADABLE errno={err}')
        else:
            res, fp, peak = (x / 1048576 for x in got)
            rss = rss_kb / 1024
            print(f'child {child.pid}: resident {res:.1f} MB (ps rss {rss:.1f} MB), footprint {fp:.1f} MB, lifetime max {peak:.1f} MB')
            if abs(res - rss) > 0.1 * rss:
                fails.append(f'resident {res:.1f} MB disagrees with ps rss {rss:.1f} MB (a wrong slot?)')
            if fp < 0.95 * mb or peak < 0.95 * mb:
                fails.append(f'footprint {fp:.1f} / lifetime max {peak:.1f} MB under {0.95 * mb:.0f} MB for a child that touched {mb} MB')
            if peak < fp:
                fails.append('the lifetime maximum is below the footprint')
    finally:
        child.kill()
        child.wait()
    gone, err = read(child.pid)
    print(f'a pid that has ended ({child.pid}): {"UNREADABLE errno=" + str(err) if gone is None else gone}')
    if gone is not None:
        fails.append('a pid that has ended was read')
    for f in fails:
        print('FAIL', f)
    print('PASS' if not fails else f'FAILED {len(fails)}')
    return 0 if not fails else 1


def main(argv):
    if argv[1:] == ['--selftest']:
        return selftest()
    rc = 0
    for p in argv[1:]:
        got, err = read(int(p))
        if got is None:
            print(f'{p} UNREADABLE errno={err}')
            rc = 1
        else:
            print(p, ' '.join(f'{x / 1048576:.1f}' for x in got))
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv))
