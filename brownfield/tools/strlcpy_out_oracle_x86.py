#!/usr/bin/env python3
"""strlcpy_out_oracle_x86.py — STATUS-vir row 870 (PREDICTIONS-ORACLE-STRLCPY-OUT; PRICE-ORACLE-X86-2 arm S): the x86-64 TEST
ORACLE for the BYTES `strlcpy_x86j_out` (S2B/X86OutSvj.lean) states: for every i < Ld, the CPU's word at dst's cell i is
`cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd` at d + i. row 780's arm (tools/strlcpy_oracle_x86.py) compared the return only.
usage: python3 -I tools/strlcpy_out_oracle_x86.py --counts     (from brownfield/; no build, no run)
       python3 -I tools/strlcpy_out_oracle_x86.py OUTDIR       (OUTDIR must not exist: the binaries go there)
Reused verbatim, LOADED BY PATH: tools/strlcpy_oracle_x86.py (`cases()`, the 1,008-case census; `BUILDS`; `tie()`, its TIE of the
return). NEW: controls/strlcpy-native/main_strlcpy_out.c, row 780's driver printing dst's Ld cells too (Ld = dsize, as row 780).
THE SPEC, transcribed from GreenStrlcpyV2.lean's `cpy` and GreenStrlcpyV1.lean's `cpyAt` (TIE lines: each definition's text, and
the conclusion's `cpy` term in X86OutSvj.lean, must be found exactly once): D = dsize (`(ofInt 64 dsize).toNat`, dsize >= 0);
D = 0: dst unchanged; else n = min(D - 1, L) bytes of src, then 0 at n, the rest of dst unchanged (0xAA, the driver's fill).
THE BUILDS, row 780's: N arm64 ASan -O0; A `-arch x86_64` ASan -O0; B `-arch x86_64` ASan -O2 (x86 runs via /usr/bin/arch).
OS-lines per build: OS1 cases whose return equals L AND whose every dst cell equals cpy's; OS2 the CONTROLS, two spec mutants
scored against the same run, each must disagree on EXACTLY the cases where it differs from cpy (computed before any run):
NONUL (no terminating 0: cell n keeps 0xAA) and TRUNC (n = min(D, L): D bytes when L >= D, no room left for the 0).
Exit 0 when the TIE and every line hold for every build, 1 otherwise. Prints no absolute path.
LIMITS: Rosetta is a translator, not an x86-64 processor; 1,008 cases (L 0..20, four patterns, two tails, six dsizes)."""
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CPY = ('def cpy (d s D L : Int) (fs fd : Int → Int) : Int → Int :=\n'
       '  if D = 0 then fd else Function.update (cpyAt d s fs fd (min (D - 1) L)) (d + min (D - 1) L) 0\n')
CPYAT = ('def cpyAt (d s : Int) (fs fd : Int → Int) (o : Int) : Int → Int :=\n'
         '  fun a => if d ≤ a ∧ a < d + o then ((BitVec.ofInt 8 (fs (s + (a - d)))).toNat : Int) else fd a\n')
CONCL = 'BitVec.ofInt 64 ((cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd) (d + (i : Int)))'
SRCS = [os.path.join(ROOT, 'controls', 'strlcpy-native', 'main_strlcpy_out.c'), os.path.join(ROOT, 'object-STRLCPY', 'strlcpy.c')]


def load(name, fn):
    s = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


OLD = load('strlcpy_oracle_x86', 'strlcpy_oracle_x86.py')


def tie():
    rd = lambda *p: open(os.path.join(ROOT, 'Brownfield', *p), encoding='utf-8').read()
    c = (rd('GreenStrlcpyV2.lean').count(CPY), rd('GreenStrlcpyV1.lean').count(CPYAT), rd('S2B', 'X86OutSvj.lean').count(CONCL))
    print('TIE: cpy\'s definition %d time(s) in GreenStrlcpyV2.lean, cpyAt\'s %d in GreenStrlcpyV1.lean, the conclusion\'s cpy term '
          '%d in X86OutSvj.lean' % c)
    return c == (1, 1, 1)


def cells(L, ds, src, mut=None):
    """dst's ds cells after the call, by cpy (Ld = D = ds, prefilled 0xAA)."""
    D = ds
    if D == 0:
        return []
    n = min(D - 1, L) if mut != 'TRUNC' else min(D, L)
    out = [src[k] & 0xff for k in range(n)]
    if mut != 'NONUL' and n < D:
        out.append(0)
    return out + [0xAA] * (D - len(out))


def fmt(L, cs):
    return '%d %s' % (L, ','.join('%02x' % c for c in cs) if cs else '-')


def counts():
    cs = OLD.cases()
    dom = sum(1 for _, L, ds, src in cs if src.index(0) == L and L < len(src) and 0 <= ds)
    want = [fmt(L, cells(L, ds, src)) for _, L, ds, src in cs]
    ctl = {m: [i for i, (_, L, ds, src) in enumerate(cs) if fmt(L, cells(L, ds, src, m)) != want[i]] for m in ('NONUL', 'TRUNC')}
    print('COUNTS: %d cases, in the domain %d' % (len(cs), dom))
    print('COUNTS: the controls must disagree on exactly: %s' % ' · '.join('%s %d' % (m, len(v)) for m, v in ctl.items()))
    return cs, dom, want, ctl


def main(argv):
    if argv == ['--counts']:
        ok = tie()
        counts()
        return 0 if ok else 1
    if len(argv) != 1 or argv[0].startswith('-'):
        print(__doc__)
        return 2
    out = argv[0]
    if os.path.exists(out):
        print('OUTDIR exists: refused')
        return 2
    os.makedirs(out)
    ok = tie()
    cs, dom, want, ctl = counts()
    ok &= dom == len(cs)
    inp = ''.join('%d %d %d%s\n' % (ds, ds, len(src), ''.join(' %d' % b for b in src)) for _, L, ds, src in cs)
    for tag, arch, flags in OLD.BUILDS:
        exe = os.path.join(out, 'strlcpy_out_' + tag)
        r = subprocess.run(['clang'] + arch + flags + ['-o', exe] + SRCS, capture_output=True, text=True)
        ft = subprocess.run(['/usr/bin/file', '-b', exe], capture_output=True, text=True).stdout.strip() if r.returncode == 0 else '-'
        good = r.returncode == 0 and ft.split()[-1] == ('x86_64' if arch else 'arm64')
        print('%s FILE: rc=%d; %s -> %s' % (tag, r.returncode, ft, 'OK' if good else 'WRONG'))
        if not good:
            ok = False
            continue
        run = subprocess.run((['/usr/bin/arch', '-x86_64'] if arch else []) + [exe], input=inp, capture_output=True, text=True,
                             env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0:halt_on_error=1'))
        rows = run.stdout.splitlines()
        asan = run.stderr.count('ERROR: AddressSanitizer')
        if len(rows) != len(cs) or run.returncode or asan:
            print('%s RUN: rc %d, ASan reports %d, %d rows for %d cases -> REFUSED' % (tag, run.returncode, asan, len(rows), len(cs)))
            ok = False
            continue
        bad = [i for i in range(len(cs)) if rows[i] != want[i]]
        print('%s OS1: %d of %d cases return L and leave every dst cell as cpy states' % (tag, len(cs) - len(bad), len(cs)))
        for i in bad[:3]:
            print('  DISAGREE %s L=%d dsize=%d: run %s, cpy %s' % (cs[i][0], cs[i][1], cs[i][2], rows[i][:60], want[i][:60]))
        c_ok = True
        for m, wset in ctl.items():
            got = [i for i, (_, L, ds, src) in enumerate(cs) if fmt(L, cells(L, ds, src, m)) != rows[i]]
            c_ok &= got == wset
            print('%s OS2 %s: disagrees on %d -> %s' % (tag, m, len(got), 'EXACTLY the predicted set' if got == wset else 'NOT it'))
        ok &= not bad and c_ok
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
