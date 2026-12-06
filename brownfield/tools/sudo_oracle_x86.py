#!/usr/bin/env python3
"""sudo_oracle_x86.py — STATUS-vir row 779 (PREDICTIONS-ORACLE-SUDO): the square's bottom edge as a TEST ORACLE, the sudo arm:
clang's x86-64 code for sudo's unescape_packed (p1 SUDO_1_9_5p1, p2 SUDO_1_9_5p2, B1 the agent fix), run under Rosetta, against what
the hardened x86 theorems PROVE our compiled code returns (PRICE-ORACLE-X86, arm O1), on tools/sudo_item5.py's populations A and B.
usage: python3 -I tools/sudo_oracle_x86.py OUTDIR      (from brownfield/; OUTDIR must not exist: the binaries and run files go there)
Reused verbatim, LOADED BY PATH: sudo_item5.py (populations(), its DRIVER, its runner native() with its outcome classification, the
model `model`/`agree`, `in_domain`, `hitsBug`), and through it sudo_d6_native.py (`spec`: row 552's spec read from the Lean
definitions; `joinS`). What is PROVED at x86 is the RETURN: p2's `unesc_x86j` the tag `vOfP (joinS …) size` (UA when |S| <= D,
else NULL) on every case; p1's `unesc_p1_x86j_value` the success tag `vT` (UA) in item 5's domain (no argument hits the bug, and
|S| <= D); B1's `unesc_b1_x86j_value` `vT` whenever |S| <= D. The user_args BYTES are compared to `spec` too: a spec comparison,
beyond the x86 conclusions.
Two builds per version, `-arch x86_64`: A ASan -O0 -g (the harness's flags), B ASan -O2 -g. `file` must say x86_64. Per build,
version and population, OS-lines:
  OS2  the return tag equals the PROVED tag on the version's domain
  OS3  the user_args bytes equal spec's cells on the same domain
  OS4  p1 and p2 against the arm64-scored MODEL (sudo_item5.agree, exact): disagreements, on every case
  OS5  B1 off its domain (|S| > D): its outcome class counts (FAULT / UA / NULL), reported beside the pin's derived figure
  OS6  the control: p1's x86 outcomes scored against p2's PROVED tag differ on exactly the cases the population predicts
       (counted from the arm64 model before any run is read)
Exit 0 when OS2-OS4 and OS6 hold for every build and population, 1 otherwise. Prints no absolute path.
LIMITS: Rosetta translates x86-64 to arm64 (not a processor); outputs on finite populations, not a simulation."""
import importlib.util
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
spec_ = importlib.util.spec_from_file_location('si', os.path.join(here, 'sudo_item5.py'))
SI = importlib.util.module_from_spec(spec_)
spec_.loader.exec_module(SI)
N = SI.N
OBJ = SI.obj
VERS = [('p1', 'unescape_packed.c'), ('p2', 'unescape_packed_fixed.c'), ('B1', 'unescape_packed_b1.c')]
BUILDS = [('A', ['-fsanitize=address', '-O0', '-g']), ('B', ['-fsanitize=address', '-O2', '-g'])]


def proved_tag(fb, k, D):
    return 'UA' if len(N.joinS(fb, k)) <= D else 'NULL'


def domain(ver, fb, k, D):
    if ver == 'p2':
        return True
    if ver == 'p1':
        return SI.in_domain(fb, k, D)
    return len(N.joinS(fb, k)) <= D


def build(outdir, tag, ver, src, flags):
    d = os.path.join(outdir, '%s-%s' % (ver, tag))
    os.mkdir(d)
    exe, drv = os.path.join(d, 'unesc'), os.path.join(d, 'driver.c')
    with open(drv, 'x') as fh:
        fh.write(SI.DRIVER)
    r = subprocess.run(['clang', '-arch', 'x86_64'] + flags + ['-o', exe, drv, os.path.join(OBJ, src)], capture_output=True, text=True)
    ft = subprocess.run(['/usr/bin/file', exe], capture_output=True, text=True).stdout.split(':', 1)[-1].strip() \
        if r.returncode == 0 else '-'
    print('OS1 %s %s build (-arch x86_64 %s): rc=%d, %d warning line(s); file: %s'
          % (tag, ver, ' '.join(flags), r.returncode, r.stderr.count('warning:'), ft))
    return (exe, d) if r.returncode == 0 and 'x86_64' in ft and 'arm64' not in ft else (None, d)


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = os.path.abspath(argv[1])
    os.mkdir(outdir)
    pops = SI.populations()
    ctl = {}
    for pn, pop in pops:
        m1 = [SI.model(fb, k, D, False) for k, D, fb in pop]
        ctl[pn] = sum(1 for (k, D, fb), o in zip(pop, m1) if o[0] != proved_tag(fb, k, D))
        print('population %s: %d cases; p1 in its domain %d; |S| <= D %d; control (p1 model vs p2 proved tag) predicts %d'
              % (pn, len(pop), sum(1 for k, D, fb in pop if SI.in_domain(fb, k, D)),
                 sum(1 for k, D, fb in pop if len(N.joinS(fb, k)) <= D), ctl[pn]))
    ok = True
    for tag, flags in BUILDS:
        for ver, src in VERS:
            exe, d = build(outdir, tag, ver, src, flags)
            if exe is None:
                ok = False
                continue
            for pn, pop in pops:
                outs = SI.native(exe, pop, d, pn)
                dom = [i for i, (k, D, fb) in enumerate(pop) if domain(ver, fb, k, D)]
                t_bad = [i for i in dom if outs[i][0] != proved_tag(pop[i][2], pop[i][0], pop[i][1])]
                b_bad = [i for i in dom if outs[i] != N.spec(pop[i][2], pop[i][0], pop[i][1])]
                print('OS2 %s %s %s: the return tag = the proved tag on %d of %d in-domain cases'
                      % (tag, ver, pn, len(dom) - len(t_bad), len(dom)))
                print('OS3 %s %s %s: the user_args bytes = spec on %d of %d in-domain cases'
                      % (tag, ver, pn, len(dom) - len(b_bad), len(dom)))
                for i in (t_bad + b_bad)[:3]:
                    print('  MISMATCH case k=%d D=%d from=%s: x86 %r, spec %r'
                          % (pop[i][0], pop[i][1], bytes(pop[i][2]).hex(), outs[i], N.spec(pop[i][2], pop[i][0], pop[i][1])))
                ok = ok and not t_bad and not b_bad
                if ver in ('p1', 'p2'):
                    mo = [SI.model(fb, k, D, ver == 'p2') for k, D, fb in pop]
                    dis = sum(1 for i in range(len(pop)) if not SI.agree(mo[i], outs[i], True))
                    print('OS4 %s %s %s: against the arm64-scored model, %d disagreement(s) of %d' % (tag, ver, pn, dis, len(pop)))
                    ok = ok and dis == 0
                if ver == 'p1':
                    c = sum(1 for i, (k, D, fb) in enumerate(pop) if outs[i][0] != proved_tag(fb, k, D))
                    print('OS6 %s p1 %s: its x86 outcomes scored against p2\'s proved tag differ on %d (the model predicts %d)'
                          % (tag, pn, c, ctl[pn]))
                    ok = ok and c == ctl[pn] and ctl[pn] > 0
                if ver == 'B1':
                    domset = set(dom)
                    off = [i for i in range(len(pop)) if i not in domset]
                    cls = {}
                    for i in off:
                        cls[outs[i][0]] = cls.get(outs[i][0], 0) + 1
                    print('OS5 %s B1 %s: off its domain (|S| > D) %d cases: %s' % (tag, pn, len(off), sorted(cls.items())))
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
