#!/usr/bin/env python3
"""cares_oracle_x86.py — STATUS-vir row 778 (PREDICTIONS-ORACLE-CARES): the square's bottom edge as a TEST ORACLE, the c-ares arm:
clang's x86-64 code for each version's size function and the one writer, run under Rosetta, against the values the hardened x86
theorems PROVE our compiled code returns (PRICE-ORACLE-X86, arm O1), on tools/cares_native.py's population.
usage: python3 -I tools/cares_oracle_x86.py OUTDIR      (from brownfield/; OUTDIR must not exist: the binaries and run files go there)
Reused verbatim, LOADED BY PATH (never copied): cares_native.py (the population `names()`, its DRIVER, its runner `native()` with
its outcome classification, the model `run_model`/`agree`, `ends_esc`); cares_count_check.py (`lc`, `cntS`: the Lean `cntK`
transcribed, checked against cares_native.count_p1 in row 709, "0 disagreements"); cares_enc_check.py (`enc`: the Lean `enc`
transcribed, checked against the writer's model). A1's count is transcribed here from GreenCaresRelA1.lean's `cntA1`
(`1 + lc (bsR name fn z 0) + (if 0 < z then 1 else 0)`): `1 + lc(s) + (1 if s else 0)`.
Three versions, each the driver + object-CARES/cares_encode.c + its size source: p1 cares_count.c (1.11.0), p2
cares_size_fixed.c (1.12.0), A1 cares_count_a1.c (the agent fix). Two builds each, `-arch x86_64`: A at the harness's flags
(-fsanitize=address -O0 -g), B with ASan at -O2 -g (faults must still be seen). `file` must say x86_64 (such a binary runs here
only through Rosetta). Per build and version, OA-lines:
  OA2  the ROOM (the size function's value; the driver's `out=+N`) equals the proved value on every name: p1 cntS(s), p2
       len(s) + 2, A1 cntA1(s)
  OA3  the writer IN DOMAIN (p1: not ends_esc; p2, A1: every name) returns the proved `retC (enc s)`: DONE, ret = len(enc) when
       enc succeeds else -1, and its first ret bytes = enc's
  OA4  p1 OFF the domain (ends_esc): a WRITE fault exactly one byte past p1's room (the arm64 FIX class's p1 side)
  OA5  p1 and p2 against the arm64-scored MODEL (cares_native.agree, exact): disagreements
  OA6  the control: A1's x86 rooms scored against p1's proved count cntS differ on exactly the names cntA1 and cntS separate
       (nonempty, last byte '.'), counted from the population by this tool before any run is read
Exit 0 when every arm holds for both builds, 1 otherwise. Prints no absolute path.
LIMITS: Rosetta translates x86-64 to arm64 (not a processor); outputs on 5,471 names, not a simulation."""
import importlib.util
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
sys.path.insert(0, here)
import cares_native as CN  # noqa: E402


def load(name, fn):
    saved = sys.argv
    sys.argv = [fn, here]          # both check tools put sys.argv[1] on sys.path at import: point it at this tools dir
    try:
        spec = importlib.util.spec_from_file_location(name, os.path.join(here, fn))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
    finally:
        sys.argv = saved
    return m


CC = load('cc', 'cares_count_check.py')
CE = load('ce', 'cares_enc_check.py')
OBJ = CN.obj
VERS = [('p1', 'cares_count.c', 'cares_count', 'int cares_count(const char *name)'),
        ('p2', 'cares_size_fixed.c', 'cares_size_fixed', 'size_t cares_size_fixed(const char *name)'),
        ('A1', 'cares_count_a1.c', 'cares_count_a1', 'int cares_count_a1(const char *name)')]
BUILDS = [('A', ['-fsanitize=address', '-O0', '-g']), ('B', ['-fsanitize=address', '-O2', '-g'])]


def cntA1(s):
    return 1 + CC.lc(s) + (1 if s else 0)


PROVED = {'p1': CC.cntS, 'p2': lambda s: len(s) + 2, 'A1': cntA1}


def build(outdir, tag, ver, src, fn, decl, flags):
    exe, drv = os.path.join(outdir, 'enc_%s_%s' % (ver, tag)), os.path.join(outdir, 'driver_%s_%s.c' % (ver, tag))
    with open(drv, 'x') as fh:
        fh.write(CN.DRIVER.replace('SIZEDECL', decl).replace('SIZEFN', fn))
    r = subprocess.run(['clang', '-arch', 'x86_64'] + flags + ['-o', exe, drv, os.path.join(OBJ, 'cares_encode.c'),
                                                               os.path.join(OBJ, src)], capture_output=True, text=True)
    ft = subprocess.run(['/usr/bin/file', exe], capture_output=True, text=True).stdout.split(':', 1)[-1].strip() \
        if r.returncode == 0 else '-'
    print('OA1 %s %s build (-arch x86_64 %s): rc=%d, %d warning line(s); file: %s'
          % (tag, ver, ' '.join(flags), r.returncode, r.stderr.count('warning:'), ft))
    return exe if r.returncode == 0 and 'x86_64' in ft and 'arm64' not in ft else None


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = os.path.abspath(argv[1])
    os.mkdir(outdir)
    pop = CN.names()
    bug = [CN.ends_esc(nm) for nm in pop]
    encs = [CE.enc(nm) for nm in pop]
    mo = [CN.run_model(nm) for nm in pop]
    sep = sum(1 for nm in pop if cntA1(nm) != CC.cntS(nm))
    print('population: %d names; ends_esc: %d; names where cntA1 and cntS differ: %d' % (len(pop), sum(bug), sep))
    ok = True
    for tag, flags in BUILDS:
        for ver, src, fn, decl in VERS:
            exe = build(outdir, tag, ver, src, fn, decl, flags)
            if exe is None:
                ok = False
                continue
            outs = CN.native(exe, pop, outdir, '%s-%s' % (ver, tag))
            want = [PROVED[ver](nm) for nm in pop]
            room_bad = [i for i, (o, size) in enumerate(outs) if size != want[i]]
            dom = [i for i in range(len(pop)) if not (ver == 'p1' and bug[i])]
            w_bad = []
            for i in dom:
                o, size = outs[i]
                out, good = encs[i]
                exp = len(out) if good else -1
                if not (o[0] == 'DONE' and o[1] == exp and (not good or o[2][:len(out)] == out)):
                    w_bad.append(i)
            print('OA2 %s %s: room = the proved value on %d of %d names'
                  % (tag, ver, len(pop) - len(room_bad), len(pop)))
            print('OA3 %s %s: the writer returns the proved retC (enc s) on %d of %d in-domain names'
                  % (tag, ver, len(dom) - len(w_bad), len(dom)))
            for i in (room_bad + w_bad)[:3]:
                print('  MISMATCH name %r: x86 %r, proved room %d, enc %r' % (bytes(pop[i]), outs[i], want[i], encs[i]))
            ok = ok and not room_bad and not w_bad
            if ver == 'p1':
                off = [i for i in range(len(pop)) if bug[i]]
                one = sum(1 for i in off if outs[i][0][:3] == ('FAULT', 'WRITE', 'out') and outs[i][0][3] == outs[i][1])
                print('OA4 %s p1: off the domain, a WRITE one byte past the room on %d of %d' % (tag, one, len(off)))
                ok = ok and one == len(off)
            if ver in ('p1', 'p2'):
                k = 0 if ver == 'p1' else 1
                dis = sum(1 for i in range(len(pop)) if not CN.agree(mo[i][k], outs[i], True))
                print('OA5 %s %s: against the arm64-scored model, %d disagreement(s) of %d' % (tag, ver, dis, len(pop)))
                ok = ok and dis == 0
            if ver == 'A1':
                ctl = sum(1 for i, (o, size) in enumerate(outs) if size != CC.cntS(pop[i]))
                print('OA6 %s A1: its x86 rooms scored against p1\'s cntS differ on %d (the population predicts %d)'
                      % (tag, ctl, sep))
                ok = ok and ctl == sep and sep > 0
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
