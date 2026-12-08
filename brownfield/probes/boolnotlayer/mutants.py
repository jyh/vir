#!/usr/bin/env python3
"""mutants.py (STATUS-vir row 917, PREDICTIONS-T-BOOLNOT-LAYER BL5): three one-replacement mutants of T's row-917 rule, each run in a
MIRROR of brownfield/ (every entry a symlink to the real one, except tools/llvm2s1.py, the mutant), so the tree's T is never edited.

usage (from brownfield/): python3 -I probes/boolnotlayer/mutants.py MIRROR_DIR OLD_T.py [--pop]
  MIRROR_DIR must not exist (it is created; nothing is written in the tree). OLD_T.py is f9dc064b's T (the population runs' OLD).
  For each mutant: the anchor must occur exactly once; the selftest's FAIL lines are printed with their arm counts and modes.
  --pop also runs the population tool each mutant names (M-BN2: t_boolnot_layer; M-FL: t_unchanged) with the mutant as NEW.
rc 0 iff every mutant's selftest reds (and, with --pop, each named population tool exits 1)."""
import os
import re
import subprocess
import sys

B = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
T = os.path.join(B, 'tools', 'llvm2s1.py')
MUTANTS = [
    ('M-BN2 the layer rule binds A, not `not A`',
     "                if boolnot and op == 'xor' and b == 'true':   # row 917: --bool-not here too, `xor i1 A, true` is L1's `not A`\n"
     "                    d = ('prim', 'not', [A])\n",
     "                if boolnot and op == 'xor' and b == 'true':   # row 917: --bool-not here too, `xor i1 A, true` is L1's `not A`\n"
     "                    d = A\n", 't_boolnot_layer'),
    ('M-FL the layer rule fires without the flag',
     "                if boolnot and op == 'xor' and b == 'true':",
     "                if op == 'xor' and b == 'true':", 't_unchanged'),
    ('M-CNT the count kept outside layer mode only',
     "            if boolnot and re.match(BOOLNOT_RE, s_):   # row 917: in layer mode too",
     "            if boolnot and not layer and re.match(BOOLNOT_RE, s_):   # row 917: in layer mode too", None),
]


def mirror(root):
    mb = os.path.join(root, 'brownfield')
    os.makedirs(os.path.join(mb, 'tools'))
    for e in os.listdir(B):
        if e != 'tools':
            os.symlink(os.path.join(B, e), os.path.join(mb, e))
    for e in os.listdir(os.path.join(B, 'tools')):
        if e != 'llvm2s1.py':
            os.symlink(os.path.join(B, 'tools', e), os.path.join(mb, 'tools', e))
    return os.path.join(mb, 'tools', 'llvm2s1.py')


def main(argv):
    if len(argv) < 3 or os.path.exists(argv[1]):
        print(__doc__, file=sys.stderr)
        return 2
    root, old, pop = argv[1], argv[2], '--pop' in argv
    src = open(T, encoding='utf-8').read()
    mt = mirror(root)
    bad = 0
    for name, a, b, tool in MUTANTS:
        n = src.count(a)
        print('== %s (anchor occurrences %d)' % (name, n))
        if n != 1:
            bad += 1
            continue
        with open(mt, 'w', encoding='utf-8') as f:
            f.write(src.replace(a, b))
        r = subprocess.run([sys.executable, '-I', mt, '--selftest'], capture_output=True, text=True)
        fails = [l.strip()[5:] for l in r.stdout.splitlines() if l.strip().startswith('FAIL ')]
        arms = {}
        for l in fails:
            k = l.split(' ')[0]
            arms[k] = arms.get(k, 0) + 1
        nomode = sum(1 for l in fails if re.match(r'A3[78] \{\} ', l))
        print('selftest rc %d; %s' % (r.returncode, r.stdout.splitlines()[0] if r.stdout else '(no output)'))
        print('FAIL lines %d; by arm %s; lines naming mode {} %d' % (len(fails), dict(sorted(arms.items())), nomode))
        for l in fails[:12]:
            print('  ' + l[:200])
        if r.returncode == 0:
            bad += 1
        if pop and tool:
            args = {'t_boolnot_layer': ['tools/t_boolnot_layer.py', old, mt], 't_unchanged': ['tools/t_unchanged.py', old, mt]}[tool]
            p = subprocess.run([sys.executable, '-I'] + args, capture_output=True, text=True, cwd=B)
            print('%s rc %d' % (tool, p.returncode))
            for l in p.stdout.splitlines():
                print('  ' + l[:220])
            if p.returncode != 1:
                bad += 1
    os.remove(mt)
    print('mutants: %s' % ('every mutant red' if not bad else '%d mutant(s) not red as required' % bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
