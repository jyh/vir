#!/usr/bin/env python3
"""oracle_x86_probe.py — STATUS-vir row 775 (PRICE-ORACLE-X86): can this box run clang's x86-64 code, with ASan, at all?
usage: python3 -I tools/oracle_x86_probe.py OUTDIR      (from brownfield/; OUTDIR must not exist: the binaries go there)
Four arms, each classified from the run's own bytes and each able to fail:
  P1  `/usr/bin/arch -x86_64 /usr/bin/uname -m` prints x86_64 (the subject reports itself; a fleet rule: never `arch`)
  P2  controls/oracle-x86/hello_x86.c built `clang -arch x86_64 -O0`: `file` says x86_64; run under Rosetta it prints
      `arch=x86_64 wrap=1` (the binary's own `__x86_64__` macro, and uint32 wrap-around)
  P3  the same file built with `-fsanitize=address -O0 -g`: runs clean under Rosetta, rc 0 (the ASan runtime starts)
  P4  controls/oracle-x86/overflow_x86.c (a planted one-byte heap overflow) with ASan: rc != 0, and ASan's report names
      `WRITE of size 1` and `0 bytes after 4-byte region` (the positive control: a clean P3 alone proves no detection)
Exit 0 when all four hold, 1 otherwise. Prints no absolute path.
LIMITS: Rosetta TRANSLATES x86-64 to arm64; these arms show the translated execution, not an x86-64 processor."""
import os
import subprocess
import sys

out = sys.argv[1]
os.mkdir(out)
src = os.path.join('controls', 'oracle-x86')
bad = 0


def run(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


def arm(name, ok, detail):
    global bad
    bad += not ok
    print('%s %s: %s' % (name, 'PASS' if ok else 'FAIL', detail))


rc, so, _ = run(['/usr/bin/arch', '-x86_64', '/usr/bin/uname', '-m'])
arm('P1', rc == 0 and so.strip() == 'x86_64', 'rc=%d uname -m under arch -x86_64 = %r (native: %r)'
    % (rc, so.strip(), run(['/usr/bin/uname', '-m'])[1].strip()))
h = os.path.join(out, 'hello_x86')
rcc = run(['clang', '-arch', 'x86_64', '-O0', '-o', h, os.path.join(src, 'hello_x86.c')])[0]
ft = run(['/usr/bin/file', h])[1].split(':', 1)[-1].strip()
rc, so, _ = run(['/usr/bin/arch', '-x86_64', h])
arm('P2', rcc == 0 and 'x86_64' in ft and rc == 0 and so.strip() == 'arch=x86_64 wrap=1',
    'cc rc=%d; file: %s; run rc=%d prints %r' % (rcc, ft, rc, so.strip()))
ha = os.path.join(out, 'hello_x86_asan')
rcc = run(['clang', '-arch', 'x86_64', '-fsanitize=address', '-O0', '-g', '-o', ha, os.path.join(src, 'hello_x86.c')])[0]
rc, so, se = run(['/usr/bin/arch', '-x86_64', ha])
arm('P3', rcc == 0 and rc == 0 and 'AddressSanitizer' not in se, 'cc rc=%d; run rc=%d prints %r; ASan lines %d'
    % (rcc, rc, so.strip(), se.count('AddressSanitizer')))
ov = os.path.join(out, 'overflow_x86')
rcc = run(['clang', '-arch', 'x86_64', '-fsanitize=address', '-O0', '-g', '-o', ov, os.path.join(src, 'overflow_x86.c')])[0]
rc, so, se = run(['/usr/bin/arch', '-x86_64', ov])
w = 'WRITE of size 1' in se
z = '0 bytes after 4-byte region' in se
arm('P4', rcc == 0 and rc != 0 and w and z, 'cc rc=%d; run rc=%d; "WRITE of size 1" %s; "0 bytes after 4-byte region" %s; '
    '"not reached" printed %s' % (rcc, rc, w, z, 'not reached' in so))
print('VERDICT: %s (%d of 4 arms fail)' % ('HOLDS' if not bad else 'FAILS', bad))
sys.exit(1 if bad else 0)
