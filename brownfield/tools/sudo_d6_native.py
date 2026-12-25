#!/usr/bin/env python3
"""sudo_d6_native.py — STATUS-vir row 552 (PREDICTIONS-SUDO-D6-NATIVE): D6's VALUE spec against the NATIVE C.

usage: sudo_d6_native.py OUTDIR        OUTDIR must not exist: a scratch dir for the binaries, the cases file and per-run files.
       CAP_MB=<n> sudo_d6_native.py --cap   shows the RSS cap binds (allocates until it exits 9)
The spec is the Lean definitions read here (GreenUnescD6V2 :22-34, GreenUnescV1's unesc/isSp): zs = the first k zero offsets of
from (Seg's least zeros); S = joinS = each argument's unesc, then 32; the result is UA iff |S| <= D (vOfP); user_args holds
S.dropLast ++ [0] (success) or S.take D (NULL), then fu = 0xAA (hOfP). Nothing expected is typed: every expected line is computed.
Prints only names relative to the brownfield dir. Exits 1 on any DN1 mismatch, p2 ASan report, uncaught mutant or build failure.
"""
import ast
import itertools
import os
import re
import resource
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object-SUDO')
ALPHA = [97, 92, 32, 9, 13, 8, 14, 128, 255]
FILL = 0xAA
CAP_MB = int(os.environ.get('CAP_MB', '2048'))


def rss_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss          # bytes on macOS
    c = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return max(r, c) / (1024 * 1024)


def check_rss():
    if rss_mb() > CAP_MB:
        print('RSS CAP: %.0f MB > %d MB, exiting' % (rss_mb(), CAP_MB))
        sys.exit(9)


def isSp(c):
    return c == 32 or (9 <= c <= 13)


def unesc(bs):
    out, i = [], 0
    while i < len(bs):
        if i + 1 < len(bs) and bs[i] == 92 and not isSp(bs[i + 1]):
            out.append(bs[i + 1])
            i += 2
        else:
            out.append(bs[i])
            i += 1
    return out


def joinS(fb, k, mut=None):
    zs = [j for j, b in enumerate(fb) if b == 0][:k]
    if len(zs) != k:
        raise SystemExit('a case with fewer than k zeros')
    S, o = [], 0
    for z in zs:
        S += (list(fb[o:z]) if mut == 'unesc' else unesc(fb[o:z])) + [32]
        o = z + 1
    return S


def spec(fb, k, D, mut=None):
    S = joinS(fb, k, mut)
    if (len(S) < D) if mut == 'split' else (len(S) <= D):
        cells = S if mut == 'nonul' else S[:-1] + [0]
        return 'UA', cells + [FILL] * (D - len(cells))
    t = S[:D]
    return 'NULL', t + [FILL] * (D - len(t))


def population():
    cases, cover_last, cover_size, cover_k = [], {b: 0 for b in ALPHA}, {'0': 0, 'S-1': 0, 'S': 0, 'S+1': 0}, {}
    for k, n in ((1, 3), (2, 2), (3, 1)):
        args = [list(t) for L in range(n + 1) for t in itertools.product(ALPHA, repeat=L)]
        for tup in itertools.product(args, repeat=k):
            fb = [b for a in tup for b in a + [0]]
            for a in tup:
                if a:
                    cover_last[a[-1]] += 1
            L = len(joinS(fb, k))
            for D, lab in sorted({(0, '0'), (L - 1, 'S-1'), (L, 'S'), (L + 1, 'S+1')}):
                cover_size[lab] += 1
                cases.append((k, D, fb))
        check_rss()
    seen, out = set(), []
    for c in cases:
        key = (c[0], c[1], tuple(c[2]))
        if key not in seen:
            seen.add(key)
            out.append(c)
    for k, D, fb in out:
        kind = spec(fb, k, D)[0]
        cover_k[(k, kind)] = cover_k.get((k, kind), 0) + 1
    return out, cover_last, cover_size, cover_k


def build(outdir, name, src):
    exe = os.path.join(outdir, name)
    r = subprocess.run(['clang', '-fsanitize=address', '-O0', '-g', '-o', exe, os.path.join(obj, 'main_d6.c'),
                        os.path.join(obj, src)], capture_output=True, text=True)
    print('build %s from object-SUDO/%s: rc=%d, %d warning line(s)' % (name, src, r.returncode, r.stderr.count('warning:')))
    return exe if r.returncode == 0 else None


def line_of(k, D, fb):
    return '%d %d %s\n' % (k, D, ''.join('%02x' % b for b in fb))


def parse_out(text):
    res = {}
    for m in re.finditer(r'^R (\d+) (UA|NULL|OTHER) (\S+)$', text, re.M):
        cells = [] if m.group(3) == '-' else [int(m.group(3)[2 * j:2 * j + 2], 16) for j in range(len(m.group(3)) // 2)]
        res[int(m.group(1))] = (m.group(2), cells)
    return res


def classify(err):
    rm = re.search(r'^RANGES from=(0x[0-9a-f]+)\+(\d+) user_args=(0x[0-9a-f]+)\+(\d+)$', err, re.M)
    am = re.search(r'^(READ|WRITE) of size (\d+) at (0x[0-9a-f]+)', err, re.M)
    if not am:
        return None
    if not rm:
        return 'UNCLASSIFIED (no RANGES)'
    a = int(am.group(3), 16)
    for name, s, n in (('from', rm.group(1), rm.group(2)), ('user_args', rm.group(3), rm.group(4))):
        s = int(s, 16)
        if s <= a <= s + int(n):
            return '%s %s %s+%d' % (am.group(1), am.group(2), name, a - s)
    return 'UNCLASSIFIED (address in neither region)'


def main(argv):
    if argv[1:2] == ['--cap']:
        hog = []
        while True:
            hog.append(bytearray(b'\x01') * (16 * 1024 * 1024))   # filled, so the pages are resident
            check_rss()
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = argv[1]
    os.makedirs(outdir)                                           # refuses an existing dir
    bad = 0
    p2, p1 = build(outdir, 'p2', 'unescape_packed_fixed.c'), build(outdir, 'p1', 'unescape_packed.c')
    if not (p1 and p2):
        return 1
    cases, cl, cs, ck = population()
    print('population: N = %d cases' % len(cases))
    print('  last byte of an argument, per alphabet byte: %s' % ', '.join('%d:%d' % (b, cl[b]) for b in ALPHA))
    print('  size choices (before dedup): %s' % ', '.join('%s:%d' % (s, cs[s]) for s in ('0', 'S-1', 'S', 'S+1')))
    print('  per (k, spec result): %s' % ', '.join('k%d %s:%d' % (k, kd, ck[(k, kd)]) for k, kd in sorted(ck)))
    cf = os.path.join(outdir, 'cases.txt')
    with open(cf, 'x') as fh:
        fh.writelines(line_of(*c) for c in cases)
    with open(cf) as fin:
        r = subprocess.run([p2], stdin=fin, capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
    check_rss()
    asan = r.stderr.count('ERROR: AddressSanitizer')
    got = parse_out(r.stdout)
    print('p2 batch: rc=%d, %d result lines, %d ASan report(s)' % (r.returncode, len(got), asan))
    if r.returncode != 0 or asan or len(got) != len(cases):
        bad += 1
    for mut in (None, 'nonul', 'split', 'unesc'):
        mism = [i for i, (k, D, fb) in enumerate(cases) if got.get(i) != spec(fb, k, D, mut)]
        print('DN%s spec%s: %d mismatch(es) of %d' % ('1' if mut is None else '2', '' if mut is None else ' mutant ' + mut,
                                                     len(mism), len(cases)))
        for i in mism[:3 if mut is None else 1]:
            k, D, fb = cases[i]
            print('    case %d: k=%d D=%d from=%s native=%s spec=%s' % (i, k, D, fb, got.get(i), spec(fb, k, D, mut)))
        if (mut is None) != (len(mism) == 0):
            bad += 1
    src = open(os.path.join(here, 'sudo_d6_witness.py'), encoding='utf-8').read()
    W = ast.literal_eval(re.search(r'^W = (\[.*?\])\n', src, re.S | re.M).group(1))
    for name, exe in (('p1', p1), ('p2', p2)):
        for wn, fb, k, lu in W:
            rr = subprocess.run([exe], input=line_of(k, lu, fb), capture_output=True, text=True,
                                env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
            c = classify(rr.stderr)
            g = parse_out(rr.stdout).get(0)
            note = ''
            if c is None and g is not None:
                note = ' (spec %s)' % ('EQUAL' if g == spec(fb, k, lu) else 'DIFFER')
                if g != spec(fb, k, lu):
                    bad += 1
            if name == 'p2' and c is not None:
                bad += 1
            print('DN3 %s %s rc=%d %s%s' % (name, wn, rr.returncode, c if c else 'RESULT %s %s' % g if g else 'NO RESULT', note))
    print('peak RSS %.0f MB (cap %d MB)' % (rss_mb(), CAP_MB))
    print('VERDICT: %s' % ('ALL HOLD' if bad == 0 else '%d FAILURE(S)' % bad))
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
