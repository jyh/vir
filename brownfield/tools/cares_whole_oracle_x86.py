#!/usr/bin/env python3
"""cares_whole_oracle_x86.py — STATUS-vir row 869 (PREDICTIONS-ORACLE-CARES-WHOLE; PRICE-ORACLE-X86-2 arm C): the square's bottom
edge as a TEST ORACLE for the whole of c-ares ares_create_query 1.12.0: clang's x86-64 code, run under Rosetta, against the value
`cares_whole_x86j_value` and `cares_whole_x86j_out` (S2B/X86Wj.lean, S2B/X86OutWj.lean) PROVE our compiled code produces:
`CWS.query` (Brownfield/CaresWholeSpec*.lean, written from tools/cares_whole_spec.py's mirror `query`, whose examples are the
native C's own outputs): the return code, *buflenp, whether *bufp is set, and the buffer's bytes.
usage: python3 -I tools/cares_whole_oracle_x86.py --counts      (from brownfield/; no build, no run: the population-derived counts)
       python3 -I tools/cares_whole_oracle_x86.py OUTDIR        (OUTDIR must not exist: the binaries go there)
Reused verbatim, LOADED BY PATH (never copied): tools/cares_whole_spec.py (`query`, `cases`, `as_native`, `bound_names`, the
three mirror mutants M1-M3), tools/cares_native.py (`names()`), tools/cares_whole_interp.py (`DRIVER`, the native driver: one
process reads every name, hex per line, and prints per case the return code, *buflenp, *bufp's tag and the buffer).
THE POPULATION: cares_native.names() + the six boundary names x max_udp_size {0, 1280} x rd {0, 1} (id 0x1234, class 1, type 1),
as row 791 measured it. THE DOMAIN (X86Wj's premises): the name's first zero at z < 2^31, the five parameters i32 (the fixed
values are), the heap region of query's size (the C's own malloc): every case is in it by construction.
THE BUILDS, each DRIVER + one source with ASan: N arm64 -O0 the VERBATIM (cares_create_query_whole.c; the native control, row
791's build); then for each of W (object-CARES/cares_create_query_w.c, the W twin T reads: its IR is the verified text) and V
(the verbatim, which cares_w_check.py ties to W on every case natively): A `-arch x86_64` -O0, B `-arch x86_64` -O2. `file`
must say arm64 for N and x86_64 for the four others. OC-lines per build:
  OC1  cases whose row equals the mirror's (rc, *buflenp, *bufp's tag and every byte of the buffer)
  OC2  the CONTROLS: each mirror mutant M1-M3 scored against the same rows; its disagreements must be EXACTLY the cases where it
       differs from the mirror, computed from the population before any run (printed by --counts)
Exit 0 when every line holds for every build, 1 otherwise. Prints no absolute path.
LIMITS: Rosetta translates x86-64 to arm64 (not a processor); 21,908 cases over cares_native's alphabet and lengths plus six
boundary names, not every C string; the allocator's NULL is outside the spec; the theorems are partial (a terminating run)."""
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OBJ = os.path.join(ROOT, 'object-CARES')
SRC = {'W': 'cares_create_query_w.c', 'V': 'cares_create_query_whole.c'}
BUILDS = [('N-V', [], '-O0', 'V', 'arm64'), ('A-W', ['-arch', 'x86_64'], '-O0', 'W', 'x86_64'),
          ('A-V', ['-arch', 'x86_64'], '-O0', 'V', 'x86_64'), ('B-W', ['-arch', 'x86_64'], '-O2', 'W', 'x86_64'),
          ('B-V', ['-arch', 'x86_64'], '-O2', 'V', 'x86_64')]


def load(name, fn):
    s = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(s)
    sys.modules[name] = m
    s.loader.exec_module(m)
    return m


CWS = load('cares_whole_spec', 'cares_whole_spec.py')
CN = load('cares_native', 'cares_native.py')
CWI = load('cares_whole_interp', 'cares_whole_interp.py')


def counts():
    pop = CN.names() + CWS.bound_names()
    cs = list(CWS.cases(pop))
    mine = [CWS.as_native(CWS.query(s, CWS.QID, rd, CWS.TYPE, CWS.CLASS, udp)) for s, udp, rd in cs]
    ctl = {}
    for m in ('M1', 'M2', 'M3'):
        ctl[m] = [i for i, (s, udp, rd) in enumerate(cs)
                  if CWS.as_native(CWS.query(s, CWS.QID, rd, CWS.TYPE, CWS.CLASS, udp, m)) != mine[i]]
    i32 = all(-2 ** 31 <= v < 2 ** 31 for v in (CWS.QID, CWS.TYPE, CWS.CLASS, 0, 1, 1280))
    dom = sum(1 for s, udp, rd in cs if len(s) < 2 ** 31 and i32)
    print('COUNTS: %d names (longest %d bytes), %d cases; in the domain (first zero < 2^31, the parameters i32): %d' % (
        len(pop), max(len(n) for n in pop), len(cs), dom))
    print('COUNTS: the controls must disagree on exactly: %s' % ' · '.join('%s %d' % (m, len(v)) for m, v in ctl.items()))
    return pop, cs, mine, ctl


def build(bdir, arch, opt, src):
    drv, exe = os.path.join(bdir, 'driver.c'), os.path.join(bdir, 'native')
    with open(drv, 'w', encoding='utf-8') as f:
        f.write(CWI.DRIVER)
    subprocess.run(['clang'] + arch + [opt, '-g', '-fsanitize=address', '-o', exe, drv, os.path.join(OBJ, SRC[src])], check=True)
    return exe, subprocess.run(['/usr/bin/file', '-b', exe], capture_output=True, text=True, check=True).stdout.strip()


def run(exe, pop):
    p = subprocess.run([exe], input=''.join(bytes(b & 0xff for b in nm).hex() + '\n' for nm in pop), capture_output=True, text=True)
    asan = 'AddressSanitizer' in p.stderr
    return p.returncode, asan, [ln.split(' ') for ln in p.stdout.splitlines()]


def main(argv):
    if argv == ['--counts']:
        counts()
        return 0
    if len(argv) != 1 or argv[0].startswith('-'):
        print(__doc__)
        return 2
    out = argv[0]
    if os.path.exists(out):
        print('OUTDIR exists: refused')
        return 2
    os.makedirs(out)
    pop, cs, mine, ctl = counts()
    ok = True
    for tag, arch, opt, src, want in BUILDS:
        bdir = os.path.join(out, tag)
        os.makedirs(bdir)
        exe, kind = build(bdir, arch, opt, src)
        good = bool(kind) and kind.split()[-1] == want
        print('%s FILE (%s): %s -> %s' % (tag, SRC[src], kind, 'OK' if good else 'WRONG ARCH'))
        rc, asan, rows = run(exe, pop)
        if rc or asan or len(rows) != len(cs):
            print('%s RUN: rc %d, ASan report %s, %d rows for %d cases -> REFUSED' % (tag, rc, asan, len(rows), len(cs)))
            ok = False
            continue
        bad = [i for i in range(len(cs)) if rows[i] != mine[i]]
        print('%s OC1: %d of %d cases equal the mirror (rc, *buflenp, *bufp, every byte)' % (tag, len(cs) - len(bad), len(cs)))
        for i in bad[:5]:
            print('  DISAGREE case %d: native %s, mirror %s' % (i, ' '.join(rows[i])[:80], ' '.join(mine[i])[:80]))
        c_ok = True
        for m, want_set in ctl.items():
            got = [i for i, (s, udp, rd) in enumerate(cs)
                   if CWS.as_native(CWS.query(s, CWS.QID, rd, CWS.TYPE, CWS.CLASS, udp, m)) != rows[i]]
            same = got == want_set
            c_ok &= same
            print('%s OC2 %s: disagrees on %d -> %s' % (tag, m, len(got), 'EXACTLY the predicted set' if same else 'NOT the predicted set'))
        ok &= good and not bad and c_ok
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
