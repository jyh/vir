#!/usr/bin/env python3
"""crc32_oracle_x86.py — STATUS-vir row 777 (PREDICTIONS-ORACLE-CRC32): the square's bottom edge as a TEST ORACLE, first arm:
clang's x86-64 code for object-CRC32/crc32_z_V1.c, run under Rosetta, against the value `crc32_x86j` PROVES our compiled code
returns (CrcSpec's crc32Val), on tools/crc32_native.py's 1,025 cases (PRICE-ORACLE-X86, arm O1).
usage: python3 -I tools/crc32_oracle_x86.py OUTDIR      (from brownfield/; OUTDIR must not exist: the binaries and run files go there)
tools/crc32_native.py is LOADED BY PATH and reused verbatim: its cases(), its crc32Val transcription (the polynomial READ from
CrcSpec.lean), and its run() (the same stdin format and parse), which this tool points at `/usr/bin/arch -x86_64 <binary>`.
Two builds of the same two C files (controls/crc32-native/main_crc.c, object-CRC32/crc32_z_V1.c), each with `-arch x86_64`:
  A  the native harness's own flags: -fsanitize=address -O0 -g -Wall
  B  -O2 -Wall, no ASan (nearer a build that ships)
Per build: `file` must say x86_64 (a Mach-O x86_64-only binary executes here only through Rosetta); then OC-lines for the real run
(cases equal to the spec, ASan reports, rc), the check value, the harness's own table mutant (`mut`: a WRITABLE copy with
crc_table[1] ^ 1), and the spec mutant (poly ^ 1) scored against the real run, exactly as crc32_native.py's CN2-CN4.
Exit 0 when every arm holds for both builds, 1 otherwise. Prints no absolute path."""
import importlib.util
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
spec = importlib.util.spec_from_file_location('cn', os.path.join(here, 'crc32_native.py'))
cn = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cn)
SRCS = [os.path.join(root, 'controls', 'crc32-native', 'main_crc.c'), os.path.join(root, 'object-CRC32', 'crc32_z_V1.c')]
BUILDS = [('A', ['-fsanitize=address', '-O0', '-g', '-Wall']), ('B', ['-O2', '-Wall'])]


def build(outdir, tag, flags):
    exe = os.path.join(outdir, 'crc_x86_' + tag)
    r = subprocess.run(['clang', '-arch', 'x86_64'] + flags + ['-o', exe] + SRCS, capture_output=True, text=True)
    ft = subprocess.run(['/usr/bin/file', exe], capture_output=True, text=True).stdout.split(':', 1)[-1].strip() \
        if r.returncode == 0 else '-'
    print('OC1 %s build (-arch x86_64 %s): rc=%d, %d warning line(s); file: %s'
          % (tag, ' '.join(flags), r.returncode, r.stderr.count('warning:'), ft))
    return exe if r.returncode == 0 and 'x86_64' in ft and 'arm64' not in ft else None


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = os.path.abspath(argv[1])
    os.mkdir(outdir)
    poly = cn.read_poly()
    print('poly read from CrcSpec.lean: %#x' % poly)
    cs = cn.cases()
    want = [cn.crc32Val(crc, d, poly) for _, crc, d in cs]
    mspec = [cn.crc32Val(crc, d, poly ^ 1) for _, crc, d in cs]
    nonempty = [i for i, c in enumerate(cs) if len(c[2]) > 0]
    zreg = [i for i in nonempty if cs[i][0] == 'zeros' and ((cn.M64 ^ (cs[i][1] % (1 << 64))) & cn.M32) == 0]
    ok = True
    for tag, flags in BUILDS:
        exe = build(outdir, tag, flags)
        if exe is None:
            ok = False
            continue
        rc, vals, asan = cn.run('/usr/bin/arch', outdir, cs, tag + '-real', ['-x86_64', exe])
        if len(vals) != len(cs):
            print('OC2 %s: the run printed %d results for %d cases (rc %d)' % (tag, len(vals), len(cs), rc))
            ok = False
            continue
        eq = sum(1 for a, b in zip(vals, want) if a == b)
        print('OC2 %s: %d cases, %d equal to the proved value (crc32Val), %d not; ASan reports %d; rc %d'
              % (tag, len(cs), eq, len(cs) - eq, asan, rc))
        for (pn, crc, d), v, s in [x for x in zip(cs, vals, want) if x[1] != x[2]][:3]:
            print('  MISMATCH %s crc=%#x len=%d: x86 %#x, proved %#x' % (pn, crc, len(d), v, s))
        chk = [v for (pn, crc, d), v in zip(cs, vals) if pn == 'digits' and crc == 0 and len(d) == 9]
        print('OC3 %s: crc32_z_V1(0, "123456789", 9) = %#x' % (tag, chk[0]))
        rc2, mvals, masan = cn.run('/usr/bin/arch', outdir, cs, tag + '-mut', ['-x86_64', exe, 'mut'])
        mdiff = sum(1 for a, b in zip(mvals, want) if a != b)
        print('OC4 %s: table mutant (crc_table[1] ^ 1): differs from the proved value on %d of %d cases; ASan reports %d; rc %d'
              % (tag, mdiff, len(cs), masan, rc2))
        ndiff = sum(1 for i in nonempty if mspec[i] != vals[i])
        zagree = sum(1 for i in zreg if mspec[i] == vals[i])
        print('OC5 %s: spec mutant (poly ^ 1) against this run: differs on %d of %d non-empty cases; agrees on %d of %d '
              'zero-register cases' % (tag, ndiff, len(nonempty), zagree, len(zreg)))
        ok = ok and eq == len(cs) and asan == 0 and rc == 0 and chk[0] == 0xcbf43926 and mdiff > 0 and rc2 == 0 \
            and ndiff >= 700 and zagree == len(zreg)
    print('peak RSS %.0f MB (cap %d MB)' % (cn.rss_mb(), cn.CAP_MB))
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
