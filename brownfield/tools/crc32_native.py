#!/usr/bin/env python3
"""crc32_native.py — STATUS-vir row 560 (PREDICTIONS-CRC32-NATIVE): the crc32 VALUE spec against the NATIVE C.

usage: python3 -I tools/crc32_native.py OUTDIR      (from brownfield/; OUTDIR must not exist: the binaries and run files go there)
       CAP_MB=<n> python3 -I tools/crc32_native.py --cap     shows the RSS cap binds (allocates until it exits 9)
The spec is CrcSpec.lean's definitions, transcribed: crcBit (shift right, XOR the polynomial when the low bit was set), crc8 (8 of
them), byteB (the cell's low 8 bits), crcRun, crc32Val (c0 = ~(crc mod 2^64) & 0xffffffff, result ^ 0xffffffff). The polynomial
is READ from CrcSpec.lean's `def poly`, never typed. The C is object-CRC32/crc32_z_V1.c, unedited, with controls/crc32-native/
main_crc.c (zlib's table included from crc32.h.upstream). Prints names relative to brownfield/ only. Exits 1 on any CN2 mismatch,
any ASan report, a control that does not red, or a build failure.
"""
import os
import re
import resource
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
CAP_MB = int(os.environ.get('CAP_MB', '2048'))
M64 = (1 << 64) - 1
M32 = (1 << 32) - 1


def rss_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss          # bytes on macOS
    c = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return max(r, c) / (1024 * 1024)


def check_rss():
    if rss_mb() > CAP_MB:
        print('RSS CAP: %.0f MB > %d MB, exiting' % (rss_mb(), CAP_MB))
        sys.exit(9)


def read_poly():
    src = open(os.path.join(root, 'Brownfield', 'CrcSpec.lean')).read()
    m = re.findall(r'^def poly : BitVec 64 := (0x[0-9a-f]+)#64$', src, re.M)
    if len(m) != 1:
        raise SystemExit('CrcSpec.lean: def poly found %d times' % len(m))
    return int(m[0], 16)


def crc32Val(crc, cells, poly):
    c = (M64 ^ (crc % (1 << 64))) & M32                                  # ~~~(ofInt 64 crc) &&& 0xffffffff
    for x in cells:
        c ^= x % 256                                                      # byteB: ofInt 8, then setWidth 64
        for _ in range(8):
            c = (c >> 1) ^ (poly if c & 1 else 0)                         # crcBit
    return c ^ M32


def cases():
    pats = {'zeros': lambda n: [0] * n, 'ff': lambda n: [255] * n, 'ramp': lambda n: [(37 * i + 11) % 256 for i in range(n)],
            'digits': lambda n: [ord('1') + i % 9 for i in range(n)]}
    seed = [12345]

    def lcg(n):
        out = []
        for _ in range(n):
            seed[0] = (seed[0] * 1103515245 + 12345) % (1 << 31)
            out.append(seed[0] >> 16 & 255)
        return out
    pats['lcg'] = lcg
    out = []
    for n in range(41):
        for pn in ('zeros', 'ff', 'ramp', 'digits', 'lcg'):
            data = pats[pn](n)
            for crc in (0, 1, M32, (1 << 32) + 5, M64):
                out.append((pn, crc, data))
    return out


def build(outdir):
    exe = os.path.join(outdir, 'crc_native')
    r = subprocess.run(['clang', '-fsanitize=address', '-O0', '-g', '-Wall', '-o', exe,
                        os.path.join(root, 'controls', 'crc32-native', 'main_crc.c'),
                        os.path.join(root, 'object-CRC32', 'crc32_z_V1.c')], capture_output=True, text=True)
    print('CN1 build: rc=%d, %d warning line(s)' % (r.returncode, r.stderr.count('warning:')))
    if r.stderr.strip():
        print('  stderr (first line): %s' % r.stderr.strip().split('\n')[0].replace(root, '.'))
    return exe if r.returncode == 0 else None


def run(exe, outdir, cs, tag, args):
    inp = ''.join('%x %d %s\n' % (crc, len(d), ''.join('%02x' % b for b in d) or '-') for _, crc, d in cs)
    r = subprocess.run([exe] + args, input=inp, capture_output=True, text=True,
                       env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0:halt_on_error=1'))
    with open(os.path.join(outdir, 'run-%s.out' % tag), 'x') as f:
        f.write(r.stdout)
    with open(os.path.join(outdir, 'run-%s.err' % tag), 'x') as f:
        f.write(r.stderr)
    check_rss()
    vals = [int(x, 16) for x in r.stdout.split()]
    asan = r.stderr.count('ERROR: AddressSanitizer')
    return r.returncode, vals, asan


def main(argv):
    if len(argv) == 2 and argv[1] == '--cap':
        hog = []
        while True:
            hog.append(bytearray(64 * 1024 * 1024))
            check_rss()
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = os.path.abspath(argv[1])
    os.mkdir(outdir)
    poly = read_poly()
    print('poly read from CrcSpec.lean: %#x' % poly)
    cs = cases()
    exe = build(outdir)
    if exe is None:
        return 1
    rc, vals, asan = run(exe, outdir, cs, 'real', [])
    if len(vals) != len(cs):
        print('the native run printed %d results for %d cases (rc %d)' % (len(vals), len(cs), rc))
        return 1
    spec = [crc32Val(crc, d, poly) for _, crc, d in cs]
    eq = sum(1 for a, b in zip(vals, spec) if a == b)
    print('CN2: %d cases, %d equal to the spec, %d not; ASan reports %d; native rc %d' % (len(cs), eq, len(cs) - eq, asan, rc))
    bad = [(pn, crc, len(d), v, s) for (pn, crc, d), v, s in zip(cs, vals, spec) if v != s][:3]
    for b in bad:
        print('  MISMATCH %s crc=%#x len=%d: native %#x, spec %#x' % b)
    cat = [v for (pn, crc, d), v in zip(cs, vals) if pn == 'digits' and crc == 0 and len(d) == 9]
    print('CN3: native crc32_z_V1(0, "123456789", 9) = %#x' % cat[0])
    nonempty = [(i, c) for i, c in enumerate(cs) if len(c[2]) > 0]
    zreg = [(i, c) for i, c in nonempty if c[0] == 'zeros' and ((M64 ^ (c[1] % (1 << 64))) & M32) == 0]
    mspec = [crc32Val(crc, d, poly ^ 1) for _, crc, d in cs]
    ndiff = sum(1 for i, _ in nonempty if mspec[i] != vals[i])
    zagree = sum(1 for i, _ in zreg if mspec[i] == vals[i])
    print('CN4 (i) spec mutant (poly ^ 1): differs on %d of %d non-empty cases; agrees on %d of %d zero-register cases' %
          (ndiff, len(nonempty), zagree, len(zreg)))
    rc2, mvals, masan = run(exe, outdir, cs, 'mut', ['mut'])
    mdiff = sum(1 for a, b in zip(mvals, spec) if a != b)
    print('CN4 (ii) native table mutant (crc_table[1] ^ 1): differs from the spec on %d of %d cases; ASan reports %d; rc %d' %
          (mdiff, len(cs), masan, rc2))
    print('peak RSS %.0f MB (cap %d MB)' % (rss_mb(), CAP_MB))
    ok = (eq == len(cs) and asan == 0 and rc == 0 and ndiff >= 700 and zagree == len(zreg) and mdiff > 0)
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
