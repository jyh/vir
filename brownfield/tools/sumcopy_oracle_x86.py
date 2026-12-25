#!/usr/bin/env python3
"""sumcopy_oracle_x86.py — STATUS-vir row 780 (PREDICTIONS-ORACLE-SUMCOPY): sum_copy's native census and its x86-64 TEST ORACLE
for `sumcopy_x86j` (S2B/X86Sfj.lean:45), whose conclusion is `valOf (b32 (sumTo f p (min n 16)))`.
usage: python3 -I tools/sumcopy_oracle_x86.py OUTDIR      (from brownfield/; OUTDIR must not exist: the binaries and run files go there)
THE SPEC, transcribed from the Lean text it is checked against here (TIE lines; the tool refuses if either anchor is not found
exactly once): the conclusion `valOf (b32 (sumTo f p (min n 16)))` in S2B/X86Sfj.lean, and Green.lean's
`def sumN … | 0 => 0 | k + 1 => sumN f p k + f (p + k)` with `sumTo f p k = sumN f p k.toNat` (so 0 when k <= 0): the sum of the
first max(0, min(n, 16)) cells, as a 32-bit word (no wrap: at most 16 * 255).
THE DOMAIN, sumcopy_x86j's premises: n in int32; min n 16 <= L (the source block's length); every cell a byte.
THE CENSUS: n in {-2^31, -100, -1, 0..20, 100, 2^31 - 1} x {zeros, ff, ramp, digits, lcg} x two block lengths (EXACTLY
max(0, min(n, 16)), and 16): 260 cases, every one in the domain.
THE BUILDS, each controls/sumcopy-native/main_sumcopy.c + object/sum_copy.c with ASan: N arm64 -O0 -g (the native control);
A `-arch x86_64` -O0 -g; B `-arch x86_64` -O2 -g (`file` must say x86_64: such a binary runs here only through Rosetta).
OM-lines per build: cases equal to the proved value; the spec mutant (clamp 15) scored against the run.
Exit 0 when the TIE and every comparison hold, 1 otherwise. LIMITS: Rosetta is a translator, not an x86-64 processor."""
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
SRCS = [os.path.join(root, 'controls', 'sumcopy-native', 'main_sumcopy.c'), os.path.join(root, 'object', 'sum_copy.c')]
BUILDS = [('N', [], ['-fsanitize=address', '-O0', '-g']), ('A', ['-arch', 'x86_64'], ['-fsanitize=address', '-O0', '-g']),
          ('B', ['-arch', 'x86_64'], ['-fsanitize=address', '-O2', '-g'])]
CONCL = 'valOf (b32 (sumTo f p (min n 16)))'
SUMN = 'def sumN (f : Int → Int) (p : Int) : Nat → Int\n  | 0 => 0\n  | k + 1 => sumN f p k + f (p + k)\n'
SUMTO = 'def sumTo (f : Int → Int) (p k : Int) : Int := sumN f p k.toNat\n'


def tie():
    x = open(os.path.join(root, 'Brownfield', 'S2B', 'X86Sfj.lean'), encoding='utf-8').read()
    g = open(os.path.join(root, 'Brownfield', 'Green.lean'), encoding='utf-8').read()
    counts = (x.count(CONCL), g.count(SUMN), g.count(SUMTO))
    print('TIE: X86Sfj.lean names %r %d time(s); Green.lean holds sumN\'s definition %d time(s) and sumTo\'s %d time(s)'
          % ((CONCL,) + counts))
    return counts == (1, 1, 1)


def proved(n, cells, clamp=16):
    k = max(0, min(n, clamp))                   # sumTo f p (min n clamp): sumN over (min n clamp).toNat cells
    s = sum(cells[:k])
    return (s + 2 ** 31) % 2 ** 32 - 2 ** 31   # b32: BitVec.ofInt 32, read back signed (printf %d)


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
    for n in [-2 ** 31, -100, -1] + list(range(21)) + [100, 2 ** 31 - 1]:
        for pn in ('zeros', 'ff', 'ramp', 'digits', 'lcg'):
            for L in (max(0, min(n, 16)), 16):
                out.append((pn, n, pats[pn](L)))
    return out


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = os.path.abspath(argv[1])
    os.mkdir(outdir)
    ok = tie()
    cs = cases()
    want = [proved(n, d) for _, n, d in cs]
    mut = [proved(n, d, 15) for _, n, d in cs]
    print('census: %d cases, every one in the domain (min n 16 <= L checked: %d violations)'
          % (len(cs), sum(1 for _, n, d in cs if min(n, 16) > len(d))))
    inp = ''.join('%d %d%s\n' % (n, len(d), ''.join(' %d' % b for b in d)) for _, n, d in cs)
    for tag, arch, flags in BUILDS:
        exe = os.path.join(outdir, 'sumcopy_' + tag)
        r = subprocess.run(['clang'] + arch + flags + ['-o', exe] + SRCS, capture_output=True, text=True)
        ft = subprocess.run(['/usr/bin/file', exe], capture_output=True, text=True).stdout.split(':', 1)[-1].strip() \
            if r.returncode == 0 else '-'
        good = r.returncode == 0 and ('x86_64' if arch else 'arm64') in ft
        print('OM1 %s build (%s): rc=%d, %d warning line(s); file: %s' % (tag, ' '.join(arch + flags), r.returncode,
                                                                          r.stderr.count('warning:'), ft))
        if not good:
            ok = False
            continue
        run = subprocess.run((['/usr/bin/arch', '-x86_64'] if arch else []) + [exe], input=inp, capture_output=True, text=True,
                             env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0:halt_on_error=1'))
        with open(os.path.join(outdir, 'run-%s.out' % tag), 'x') as f:
            f.write(run.stdout)
        vals = [int(x) for x in run.stdout.split()]
        asan = run.stderr.count('ERROR: AddressSanitizer')
        if len(vals) != len(cs):
            print('OM2 %s: the run printed %d values for %d cases (rc %d)' % (tag, len(vals), len(cs), run.returncode))
            ok = False
            continue
        eq = sum(1 for v, w in zip(vals, want) if v == w)
        print('OM2 %s: %d of %d cases equal to the proved value (b32 (sumTo f p (min n 16))); ASan reports %d; rc %d'
              % (tag, eq, len(cs), asan, run.returncode))
        for (pn, n, d), v, w in [x for x in zip(cs, vals, want) if x[1] != x[2]][:3]:
            print('  MISMATCH %s n=%d L=%d: run %d, proved %d' % (pn, n, len(d), v, w))
        md = sum(1 for v, m in zip(vals, mut) if v != m)
        print('OM3 %s: the spec mutant (clamp 15) differs from this run on %d of %d cases' % (tag, md, len(cs)))
        ok = ok and eq == len(cs) and asan == 0 and run.returncode == 0 and md > 0
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
