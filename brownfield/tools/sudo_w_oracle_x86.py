#!/usr/bin/env python3
r"""sudo_w_oracle_x86.py — STATUS-vir row 871 (PREDICTIONS-ORACLE-SUDO-W; PRICE-ORACLE-X86-2 arm W): the square's bottom edge as a
TEST ORACLE for sudo set_cmnd's FIXED W twin (object-SUDO/unescape_fixed_w.c, 1.9.5p2's form): clang's x86-64 code, run under
Rosetta, against what `unesc_w_x86j_value` (S2B/X86Uw.lean) and `unesc_w_x86j_out` (S2B/X86OutUw.lean) prove our compiled code
does: return `(true, 0)` (user_args, not NULL, at its block's offset 0) with the heap holding `(joinW s1 s2 f1 f2 z1 z2 ts).dropLast
++ [0]` (Brownfield/UnescWSpec.lean; `unesc` from GreenUnescV1.lean).
⚖️ THE HELM'S CONDITION (@130,049,419), carried: under `--in-tag` OUR caller's NewArgv holds TAGS (1 for s1, 2 for s2), not
addresses, so the program our theorems state is not byte for byte sudo's caller. Here the NATIVE caller passes real pointers
(the driver maps tag j to S_j); the comparison is of the returned bytes, which do not depend on how the arguments are named.
usage: python3 -I tools/sudo_w_oracle_x86.py --counts      (from brownfield/; no build, no run: the population-derived counts)
       python3 -I tools/sudo_w_oracle_x86.py OUTDIR        (OUTDIR must not exist: the binaries go there)
Reused, LOADED BY PATH: tools/sudo_d6_native.py (`ALPHA`, `isSp`, `unesc`: row 552's mirror of GreenUnescV1's `unesc`, checked
against the native C there). NEW: object-SUDO/w_native_batch.c (w_native.c's harness for many cases in one process, the fixed twin
only; w_native.c stays, and serves OW3).
THE CENSUS (in the theorems' domain by construction: ts nonempty, each tag 1 or 2, NewArgv = [0] + ts + [0]; each string's bytes
nonzero, then one NUL, in a block of exactly that length; the heap is the C's own malloc of sizeW): every string of 0..2 bytes
over ALPHA (91) as s1 and as s2, times ts in [1], [2], [1, 2], [2, 1], [2, 2], [1, 2, 1].
THE SPEC: joinW = for each tag, unesc(that string's bytes) then one space; the heap's list = joinW without its last byte, then 0;
the driver prints the returned buffer up to and including its first NUL, so the list is compared whole (it holds no zero before
its end), and the heap's cells past it (the malloc's own) are not.
THE BUILDS: N arm64 ASan -O0; A `-arch x86_64` ASan -O0; B `-arch x86_64` ASan -O2 (`file` must say so). OW-lines per build:
  OW1  cases whose output equals the spec's (`STR` and every byte; a NULL or a fault fails)
  OW2  the CONTROLS: two spec mutants, NOUNESC (each argument copied raw) and NOSEP (no space between arguments), each must
       disagree on EXACTLY the cases where it differs from the spec, computed from the population before any run
  OW3  the CVE on the same build, through w_native.c: p1 (unescape_w.c, 1.9.5p1's form) on `a\` reads one byte past its 3-byte
       block (ASan READ at 3), and p2 on the same case returns `STR 61,5c,00` (the row 818 pair, object-SUDO/w.native.txt)
TIE lines (textual; each must be found exactly once): GreenUnescV1's `unesc` equations, UnescWSpec's `joinW` equations, and
X86OutUw's conclusion term. Exit 0 when the TIE and every line hold for every build, 1 otherwise. Prints no absolute path.
LIMITS: Rosetta is a translator, not an x86-64 processor; strings of at most 2 bytes over ALPHA's 9 bytes, at most 3 arguments;
not every input; the theorems are partial (the value is compared where the binary returns)."""
import importlib.util
import itertools
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SUDO = os.path.join(ROOT, 'object-SUDO')
UNESC = ('def unesc : List Nat → List Nat\n  | [] => []\n  | [b] => [b]\n'
         '  | b :: c :: r => if b = 92 ∧ isSp c = false then c :: unesc r else b :: unesc (c :: r)\n')
JOINW = ('def joinW (s1 s2 : Int) (f1 f2 : Int → Int) (z1 z2 : Int) : List Int → List Nat\n  | [] => []\n'
         '  | t :: ts => unesc (argW s1 s2 f1 f2 z1 z2 t) ++ (32 :: joinW s1 s2 f1 f2 z1 z2 ts)\n')
CONCL = '((put call ((joinW s1 s2 f1 f2 z1 z2 ts).dropLast ++ [0]) fu) (call + (i : Int)))'
TAGS = [[1], [2], [1, 2], [2, 1], [2, 2], [1, 2, 1]]
BUILDS = [('N', [], '-O0', 'arm64'), ('A', ['-arch', 'x86_64'], '-O0', 'x86_64'), ('B', ['-arch', 'x86_64'], '-O2', 'x86_64')]
FLAGS = ['-g', '-fsanitize=address', '-fno-omit-frame-pointer']


def load(name, fn):
    s = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


D6 = load('sudo_d6_native', 'sudo_d6_native.py')


def tie():
    rd = lambda *p: open(os.path.join(ROOT, 'Brownfield', *p), encoding='utf-8').read()
    c = (rd('GreenUnescV1.lean').count(UNESC), rd('UnescWSpec.lean').count(JOINW), rd('S2B', 'X86OutUw.lean').count(CONCL))
    print('TIE: unesc %d time(s) in GreenUnescV1.lean, joinW %d in UnescWSpec.lean, the conclusion term %d in X86OutUw.lean' % c)
    return c == (1, 1, 1)


def population():
    strs = [list(p) for n in range(3) for p in itertools.product(D6.ALPHA, repeat=n)]
    return [(a, b, ts) for a in strs for b in strs for ts in TAGS]


def spec(a, b, ts, mut=None):
    j = []
    for t in ts:
        arg = a if t == 1 else b
        j += (list(arg) if mut == 'NOUNESC' else D6.unesc(list(arg))) + ([] if mut == 'NOSEP' else [32])
    lst = (j[:-1] if mut != 'NOSEP' else j) + [0]
    return 'STR ' + ','.join('%02x' % x for x in lst)


def line(a, b, ts):
    hx = lambda s: ','.join('%02x' % x for x in list(s) + [0])
    return '%s %s %s' % (hx(a), hx(b), ','.join(str(t) for t in [0] + ts + [0]))


def counts():
    cs = population()
    dom = sum(1 for a, b, ts in cs if ts and all(t in (1, 2) for t in ts) and 0 not in a and 0 not in b)
    want = [spec(*c) for c in cs]
    ctl = {m: [i for i, c in enumerate(cs) if spec(*c, mut=m) != want[i]] for m in ('NOUNESC', 'NOSEP')}
    print('COUNTS: %d cases (91 strings each side x %d tag lists); in the domain %d' % (len(cs), len(TAGS), dom))
    print('COUNTS: the controls must disagree on exactly: %s' % ' · '.join('%s %d' % (m, len(v)) for m, v in ctl.items()))
    return cs, dom, want, ctl


def cve(bdir, arch, opt):
    exe = os.path.join(bdir, 'w_native')
    subprocess.run(['clang'] + arch + [opt] + FLAGS + ['-o', exe] +
                   [os.path.join(SUDO, f) for f in ('w_native.c', 'unescape_w.c', 'unescape_fixed_w.c')], check=True)
    res = []
    for rel in ('p1', 'p2'):
        p = subprocess.run([exe, rel, '61,5c,00', '78,79,7a,00', '0,1,0'], capture_output=True, text=True,
                           env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        k = re.search(r'ERROR: AddressSanitizer: (\S+)', p.stderr)
        rw = re.search(r'(READ|WRITE) of size', p.stderr)
        loc = re.search(r'located (\d+) bytes (?:after|to the right of) (\d+)-byte region', p.stderr)
        if k:
            res.append('ASAN:%s %s at %d of a %s-byte region' % (k.group(1), rw.group(1) if rw else '?',
                       int(loc.group(1)) + int(loc.group(2)) if loc else -1, loc.group(2) if loc else '?'))
        else:
            res.append(p.stdout.strip())
    return res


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
    inp = ''.join(line(*c) + '\n' for c in cs)
    for tag, arch, opt, kind in BUILDS:
        bdir = os.path.join(out, tag)
        os.makedirs(bdir)
        exe = os.path.join(bdir, 'w_batch')
        subprocess.run(['clang'] + arch + [opt] + FLAGS + ['-o', exe, os.path.join(SUDO, 'w_native_batch.c'),
                                                            os.path.join(SUDO, 'unescape_fixed_w.c')], check=True)
        ft = subprocess.run(['/usr/bin/file', '-b', exe], capture_output=True, text=True).stdout.strip()
        good = ft.split()[-1] == kind
        print('%s FILE: %s -> %s' % (tag, ft, 'OK' if good else 'WRONG'))
        run = subprocess.run([exe], input=inp, capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        rows = run.stdout.splitlines()
        asan = run.stderr.count('ERROR: AddressSanitizer')
        if not good or run.returncode or asan or len(rows) != len(cs):
            print('%s RUN: rc %d, ASan reports %d, %d rows for %d cases -> REFUSED' % (tag, run.returncode, asan, len(rows), len(cs)))
            ok = False
            continue
        bad = [i for i in range(len(cs)) if rows[i] != want[i]]
        print('%s OW1: %d of %d cases return the spec\'s bytes (STR, every byte through the NUL)' % (tag, len(cs) - len(bad), len(cs)))
        for i in bad[:3]:
            print('  DISAGREE %s: run %s, spec %s' % (line(*cs[i]), rows[i][:60], want[i][:60]))
        c_ok = True
        for m, wset in ctl.items():
            got = [i for i, c in enumerate(cs) if spec(*c, mut=m) != rows[i]]
            c_ok &= got == wset
            print('%s OW2 %s: disagrees on %d -> %s' % (tag, m, len(got), 'EXACTLY the predicted set' if got == wset else 'NOT it'))
        p1, p2 = cve(bdir, arch, opt)
        w3 = p1 == 'ASAN:heap-buffer-overflow READ at 3 of a 3-byte region' and p2 == 'STR 61,5c,00'
        print('%s OW3: p1 on `a\\`: %s; p2: %s -> %s' % (tag, p1, p2, 'the CVE pair' if w3 else 'NOT the CVE pair'))
        ok &= not bad and c_ok and w3
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
