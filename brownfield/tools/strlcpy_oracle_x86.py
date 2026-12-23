#!/usr/bin/env python3
"""strlcpy_oracle_x86.py — STATUS-vir row 780 (PREDICTIONS-ORACLE-STRLCPY): strlcpy's native census and its x86-64 TEST ORACLE
for `strlcpy_x86j` (S2B/X86Svj.lean) and `strlcpy_x86j_of_gen` (S2B/X86GenCSj.lean), both over `eTySj dsize`, both concluding
with `valOf (.const (.bits .w64 (BitVec.ofInt 64 L)) : Atom₂)`: the return is L, the index of src's first NUL.
usage: python3 -I tools/strlcpy_oracle_x86.py OUTDIR      (from brownfield/; OUTDIR must not exist: the binaries and run files go there)
THE TIE (textual; the tool refuses unless each anchor is found exactly once): the conclusion above in each file, and X86Svj's
premises `(hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L)` (L is where the first NUL sits).
THE DOMAIN, the premises: 0 <= dsize <= Ld; L < Ls; src[L] = 0 and no zero before; every cell a byte.
THE CENSUS: L in 0..20 x four NUL-free patterns {'a'*, ramp 1..255, digits, lcg mapped off 0} x two source tails (EXACTLY L + 1
bytes, and L + 1 followed by [97, 0]) x dsize in {0, 1, L, L + 1, L + 5, 16} with Ld = dsize exactly: 1,008 cases, all in the
domain. THE BUILDS, each controls/strlcpy-native/main_strlcpy.c + object-STRLCPY/strlcpy.c with ASan: N arm64 -O0 -g; A
`-arch x86_64` -O0 -g; B `-arch x86_64` -O2 -g (`file` must say x86_64). OL-lines per build: cases whose return equals the proved
L; the spec mutant (a return truncated to min(L, dsize)) scored against the run. Exit 0 when the TIE and every comparison hold.
LIMITS: Rosetta is a translator, not an x86-64 processor; the dst bytes are not compared (the theorems state the return only)."""
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
SRCS = [os.path.join(root, 'controls', 'strlcpy-native', 'main_strlcpy.c'), os.path.join(root, 'object-STRLCPY', 'strlcpy.c')]
BUILDS = [('N', [], ['-fsanitize=address', '-O0', '-g']), ('A', ['-arch', 'x86_64'], ['-fsanitize=address', '-O0', '-g']),
          ('B', ['-arch', 'x86_64'], ['-fsanitize=address', '-O2', '-g'])]
CONCL = 'valOf (.const (.bits .w64 (BitVec.ofInt 64 L)) : Atom₂)'
PREM = '(hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L)'


def tie():
    a = open(os.path.join(root, 'Brownfield', 'S2B', 'X86Svj.lean'), encoding='utf-8').read()
    b = open(os.path.join(root, 'Brownfield', 'S2B', 'X86GenCSj.lean'), encoding='utf-8').read()
    counts = (a.count(CONCL), b.count(CONCL), a.count(PREM))
    print('TIE: the conclusion %d time(s) in X86Svj.lean and %d in X86GenCSj.lean; the NUL premises %d time(s) in X86Svj.lean'
          % counts)
    return counts == (1, 1, 1)


def cases():
    seed = [12345]

    def lcg(n):
        out = []
        for _ in range(n):
            seed[0] = (seed[0] * 1103515245 + 12345) % (1 << 31)
            out.append((seed[0] >> 16 & 255) or 1)
        return out
    pats = {'a': lambda n: [97] * n, 'ramp': lambda n: [(37 * i + 11) % 255 + 1 for i in range(n)],
            'digits': lambda n: [ord('1') + i % 9 for i in range(n)], 'lcg': lcg}
    out = []
    for L in range(21):
        for pn in ('a', 'ramp', 'digits', 'lcg'):
            body = pats[pn](L)
            for tail in ([0], [0, 97, 0]):
                for ds in (0, 1, L, L + 1, L + 5, 16):
                    out.append((pn, L, ds, body + tail))
    return out


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = os.path.abspath(argv[1])
    os.mkdir(outdir)
    ok = tie()
    cs = cases()
    bad_dom = sum(1 for _, L, ds, src in cs if not (src.index(0) == L and L < len(src) and 0 <= ds))
    want = [L for _, L, ds, src in cs]
    mut = [min(L, ds) for _, L, ds, src in cs]
    print('census: %d cases; domain violations %d' % (len(cs), bad_dom))
    ok = ok and bad_dom == 0
    inp = ''.join('%d %d %d%s\n' % (ds, ds, len(src), ''.join(' %d' % b for b in src)) for _, L, ds, src in cs)
    for tag, arch, flags in BUILDS:
        exe = os.path.join(outdir, 'strlcpy_' + tag)
        r = subprocess.run(['clang'] + arch + flags + ['-o', exe] + SRCS, capture_output=True, text=True)
        ft = subprocess.run(['/usr/bin/file', exe], capture_output=True, text=True).stdout.split(':', 1)[-1].strip() \
            if r.returncode == 0 else '-'
        good = r.returncode == 0 and ('x86_64' if arch else 'arm64') in ft
        print('OL1 %s build (%s): rc=%d, %d warning line(s); file: %s' % (tag, ' '.join(arch + flags), r.returncode,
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
            print('OL2 %s: the run printed %d values for %d cases (rc %d)' % (tag, len(vals), len(cs), run.returncode))
            ok = False
            continue
        eq = sum(1 for v, w in zip(vals, want) if v == w)
        print('OL2 %s: %d of %d cases return the proved L; ASan reports %d; rc %d' % (tag, eq, len(cs), asan, run.returncode))
        for (pn, L, ds, src), v in [(c, v) for c, v, w in zip(cs, vals, want) if v != w][:3]:
            print('  MISMATCH %s L=%d dsize=%d: run %d' % (pn, L, ds, v))
        md = sum(1 for v, m in zip(vals, mut) if v != m)
        print('OL3 %s: the spec mutant (min(L, dsize)) differs from this run on %d of %d cases' % (tag, md, len(cs)))
        ok = ok and eq == len(cs) and asan == 0 and run.returncode == 0 and md > 0
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
