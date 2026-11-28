#!/usr/bin/env python3
"""run_diff.py — T's term under the reference S1 interpreter against the NATIVE binary of the same C, on random inputs.

usage: run_diff.py [--n 400] [--seed 20261128] [--mutant PATH_TO_llvm2s1.py] [--poison]   (rc 0 all agree, 1 any differ)
Builds `main.c` + object/sum_copy.c with clang -O0 into a temporary directory, feeds both the same lines "n b0 … b15", and compares
the native result with T's interpreter result. A check is validated by its ability to fail: run it with --mutant on a T mutant and it
must report differences (the zext mutant gave 331/400).
"""
import os, random, subprocess, sys, tempfile, importlib.util

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', '..', 'object')
args = sys.argv[1:]
N = int(args[args.index('--n') + 1]) if '--n' in args else 400
seed = int(args[args.index('--seed') + 1]) if '--seed' in args else 20261128
tpath = args[args.index('--mutant') + 1] if '--mutant' in args else os.path.join(here, '..', 'llvm2s1.py')
spec = importlib.util.spec_from_file_location('T', tpath); T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
rnd = random.Random(seed)
lines = [[rnd.choice(list(range(-3, 21)) + [2 ** 31 - 1, -2 ** 31])] + [rnd.randrange(256) for _ in range(16)] for _ in range(N)]
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, 'native')
    subprocess.run(['clang', '-O0', '-o', exe, os.path.join(here, 'main.c'), os.path.join(obj, 'sum_copy.c')], check=True)
    out = subprocess.run([exe], input='\n'.join(' '.join(map(str, l)) for l in lines) + '\n', capture_output=True, text=True, check=True).stdout
nat = [int(x) for x in out.split()]
prog, _, _ = T.translate(open(os.path.join(obj, 'sum_copy.O0.ll')).read(), poison='--poison' in args)
bad = 0
for l, want in zip(lines, nat):
    r = T.interp(prog, {'src': ('cap', 0), 'n': l[0]}, {'H': {j: l[1 + j] for j in range(16)}, 'R': {0: 16}})
    if not (r[0] == 'done' and r[1] == ('int', want)):
        bad += 1
print('run_diff: %d agree, %d differ, of %d (seed %d, T=%s)' % (len(nat) - bad, bad, len(nat), seed, os.path.relpath(tpath, here)))
sys.exit(1 if bad or len(nat) != N else 0)
