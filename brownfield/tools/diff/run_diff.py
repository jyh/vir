#!/usr/bin/env python3
"""run_diff.py — T's term under the reference S1 interpreter against the NATIVE binary of the same C, on random inputs.

usage: run_diff.py [--n 400] [--seed 20261128] [--mutant PATH_TO_llvm2s1.py] [--poison] [--file sum_copy|plant_R1|plant_R2] [--asan]
       (rc 0 all agree, 1 any differ, 2 refused)
--file picks the frozen object's C file and its -O0 IR (default sum_copy). --asan builds the native side with AddressSanitizer and runs
each input in its OWN process. A native ASan report is a FAULT, and it must coincide with a T fault OF THE SAME ACCESS KIND (ASan READ = T's load fault,
WRITE = its store fault); any other line must agree on the value. The plants have out-of-bounds accesses, so a plant without --asan is REFUSED (native UB could read
garbage and agree by accident).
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
fname = args[args.index('--file') + 1] if '--file' in args else 'sum_copy'
asan = '--asan' in args
if fname not in ('sum_copy', 'plant_R1', 'plant_R2'):
    print('run_diff: REFUSED, unknown --file %r' % fname); sys.exit(2)
if fname != 'sum_copy' and not asan:
    print('run_diff: REFUSED, a plant needs --asan (its out-of-bounds access is UB natively)'); sys.exit(2)
spec = importlib.util.spec_from_file_location('T', tpath); T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
rnd = random.Random(seed)
lines = [[rnd.choice(list(range(-3, 21)) + [2 ** 31 - 1, -2 ** 31])] + [rnd.randrange(256) for _ in range(16)] for _ in range(N)]
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, 'native')
    cc = ['clang', '-O0', '-g'] + (['-fsanitize=address', '-fno-omit-frame-pointer'] if asan else [])
    subprocess.run(cc + ['-o', exe, os.path.join(here, 'main.c'), os.path.join(obj, fname + '.c')], check=True)
    if asan:
        nat = []
        for l in lines:
            r = subprocess.run([exe], input=' '.join(map(str, l)) + '\n', capture_output=True, text=True)
            kind = 'READ' if 'READ of size' in r.stderr else 'WRITE' if 'WRITE of size' in r.stderr else '?'
            nat.append('FAULT:' + kind if r.returncode != 0 and 'AddressSanitizer' in r.stderr else int(r.stdout.split()[0]) if r.returncode == 0 else 'ERROR')
    else:
        out = subprocess.run([exe], input='\n'.join(' '.join(map(str, l)) for l in lines) + '\n', capture_output=True, text=True, check=True).stdout
        nat = [int(x) for x in out.split()]
layer = '--layer' in args   # O111 item 2 (PREDICTIONS-T-LAYER TL2): T's layer mode; a `bits 32` answer is read signed (int32_t)
nodefault = '--no-default' in args   # row 517 (PREDICTIONS-TYPED-PROBE TP2): T's dispatcher with its last tag unguarded
prog, _, _ = T.translate(open(os.path.join(obj, fname + '.O0.ll')).read(), poison='--poison' in args, layer=layer,
                         **({'nodefault': True} if nodefault else {}))
faults = 0
bad = 0
for l, want in zip(lines, nat):
    r = T.interp(prog, {'src': ('cap', 0), 'n': l[0]}, {'H': {j: l[1 + j] for j in range(16)}, 'R': {0: 16}})
    if isinstance(want, str) and want.startswith('FAULT:'):
        # the SAME access must fault: ASan's READ is T's load fault, its WRITE is T's store fault (a coarser match let a mutant live)
        faults += 1
        tk = 'READ' if r[0] == 'stuck' and r[1].startswith('load index fault') else 'WRITE' if r[0] == 'stuck' and r[1].startswith('store index fault') else '-'
        ok = tk == want[len('FAULT:'):]
    else:
        got = ('int', T._sx(r[1][2], r[1][1])) if layer and r[0] == 'done' and r[1][0] == 'bits' else r[1] if r[0] == 'done' else None
        ok = r[0] == 'done' and got == ('int', want)
    if not ok:
        bad += 1
print('run_diff: %d agree, %d differ, of %d (seed %d, file %s, %s, faults %d, T=%s%s%s)' % (len(nat) - bad, bad, len(nat), seed,
      fname, 'asan' if asan else 'plain', faults, os.path.relpath(tpath, here), ', layer' if layer else '',
      ', no-default (term has %d canonical-fault apps)' % repr(prog).count(repr(T.FAULT)) if nodefault else ''))
sys.exit(1 if bad or len(nat) != N else 0)
