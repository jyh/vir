#!/usr/bin/env python3
"""adler_oracle_x86.py — STATUS-vir row 780 (PREDICTIONS-ORACLE-ADLER): the square's bottom edge as a TEST ORACLE for adler32
(`adler_x86j`, S2B/X86Avj.lean, whose conclusion is AdlerSpec's `adlerVal`), with the native census it needs first.
usage: python3 -I tools/adler_oracle_x86.py OUTDIR      (from brownfield/; OUTDIR must not exist: the binaries and run files go there)
THE SPEC: AdlerSpec.lean's sumA, sumB, half0, half1, adA, adB, adlerVal, transcribed below over a byte list, and TIED to the Lean
file's own bytes: its `example : adlerVal A F 0 N = V` / `≠ V` lines (VA1, the native C's four outputs) are PARSED from the file
(F is `wikiCells`, whose list is parsed from its `def`, or `(fun _ => K)`) and each must hold of the transcription (TIE line).
THE CENSUS (crc32_native.py's patterns): lengths 0..40 x {zeros, ff, ramp, digits, lcg} x five running checksums
{1, 0, the valid maximum 65520*65536+65520, a0 invalid 65535, b0 invalid 65535*65536+65520}: 1,025 cases. THE DOMAIN is
adler_x86j's premise `hb0`: when len = 1, half1 < 65521 (its other premises hold of every case here).
THE BUILDS, each tools/diff/main_adler.c + object-ADLER/adler32_z.c: N arm64 -O0 (controls/adler-value-1/CMD.txt's recipe, the
native control); A `-arch x86_64` ASan -O0 -g; B `-arch x86_64` ASan -O2 -g (`file` must say x86_64; such a binary runs here only
through Rosetta). Per build, OD-lines: in-domain cases equal to adlerVal; off-domain cases equal to it (REPORTED, not compared);
the spec mutant (BASE 65521 -> 65519) scored against the run. Exit 0 when the TIE and every in-domain comparison hold, 1 otherwise.
LIMITS: Rosetta is a translator, not an x86-64 processor; outputs on 1,025 inputs, not a simulation."""
import os
import re
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
SRCS = [os.path.join(root, 'tools', 'diff', 'main_adler.c'), os.path.join(root, 'object-ADLER', 'adler32_z.c')]
BUILDS = [('N', [], ['-O0']), ('A', ['-arch', 'x86_64'], ['-fsanitize=address', '-O0', '-g']),
          ('B', ['-arch', 'x86_64'], ['-fsanitize=address', '-O2', '-g'])]
M64 = (1 << 64) - 1


def adler_val(av, cells, base=65521):
    """AdlerSpec.lean: adlerVal av f p n = adB % 65521 * 65536 + adA % 65521, adA = half0 av + sumA, adB = half1 av + sumB."""
    h0, h1 = av % 65536, av // 65536 % 65536
    sa = sb = 0
    for b in cells:
        sa += b % 256                        # byteN: the cell's low 8 bits
        sb += h0 + sa                        # sumB's step: a0 + sumA (n + 1)
    return (h1 + sb) % base * 65536 + (h0 + sa) % base


def tie():
    src = open(os.path.join(root, 'Brownfield', 'AdlerSpec.lean'), encoding='utf-8').read()
    wm = re.findall(r'^def wikiCells .*?\(\[([0-9, ]+)\] : List Int\)', src, re.M)
    if len(wm) != 1:
        raise SystemExit('AdlerSpec.lean: def wikiCells found %d times' % len(wm))
    wiki = [int(x) for x in wm[0].split(',')]
    ex = re.findall(r'^example : adlerVal (\d+) (wikiCells|\(fun _ => (\d+)\)) 0 (\d+) (=|≠) (\d+) := by decide$', src, re.M)
    ok = len(ex) == 4
    for av, f, k, n, rel, v in ex:
        n = int(n)
        cells = wiki[:n] + [0] * max(0, n - len(wiki)) if f == 'wikiCells' else [int(k)] * n
        got = adler_val(int(av), cells)
        hold = (got == int(v)) if rel == '=' else (got != int(v))
        ok = ok and hold
        print('TIE adlerVal %s %s 0 %d %s %s: transcription %d, %s' % (av, f, n, rel, v, got, 'holds' if hold else 'FAILS'))
    print('TIE: %d example line(s) parsed from AdlerSpec.lean; %s' % (len(ex), 'ALL HOLD' if ok else 'FAILS'))
    return ok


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
            for av in (1, 0, 65520 * 65536 + 65520, 65535, 65535 * 65536 + 65520):
                out.append((pn, av, data))
    return out


def in_domain(av, data):
    return not (len(data) == 1 and av // 65536 % 65536 >= 65521)


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = os.path.abspath(argv[1])
    os.mkdir(outdir)
    ok = tie()
    cs = cases()
    want = [adler_val(av, d) for _, av, d in cs]
    mut = [adler_val(av, d, 65519) for _, av, d in cs]
    dom = [i for i, (_, av, d) in enumerate(cs) if in_domain(av, d)]
    off = [i for i in range(len(cs)) if i not in set(dom)]
    print('census: %d cases; in the domain %d; off it %d' % (len(cs), len(dom), len(off)))
    inp = ''.join('%d %d%s\n' % (av, len(d), ''.join(' %d' % b for b in d)) for _, av, d in cs)
    for tag, arch, flags in BUILDS:
        exe = os.path.join(outdir, 'adler_' + tag)
        r = subprocess.run(['clang'] + arch + flags + ['-o', exe] + SRCS, capture_output=True, text=True)
        ft = subprocess.run(['/usr/bin/file', exe], capture_output=True, text=True).stdout.split(':', 1)[-1].strip() \
            if r.returncode == 0 else '-'
        want_arch = 'x86_64' if arch else 'arm64'
        good = r.returncode == 0 and want_arch in ft
        print('OD1 %s build (%s): rc=%d, %d warning line(s); file: %s' % (tag, ' '.join(arch + flags), r.returncode,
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
            print('OD2 %s: the run printed %d values for %d cases (rc %d)' % (tag, len(vals), len(cs), run.returncode))
            ok = False
            continue
        eq = sum(1 for i in dom if vals[i] == want[i])
        oeq = sum(1 for i in off if vals[i] == want[i])
        print('OD2 %s: %d of %d in-domain cases equal to the proved value (adlerVal); ASan reports %d; rc %d'
              % (tag, eq, len(dom), asan, run.returncode))
        for i in [i for i in dom if vals[i] != want[i]][:3]:
            print('  MISMATCH %s av=%d len=%d: run %d, proved %d' % (cs[i][0], cs[i][1], len(cs[i][2]), vals[i], want[i]))
        print('OD3 %s: off the domain (len 1, b0 >= 65521), %d of %d equal adlerVal (reported, not compared)'
              % (tag, oeq, len(off)))
        md = sum(1 for i in dom if mut[i] != vals[i])
        print('OD4 %s: the spec mutant (BASE 65519) differs from this run on %d of %d in-domain cases' % (tag, md, len(dom)))
        ok = ok and eq == len(dom) and asan == 0 and run.returncode == 0 and md > 0
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
