#!/usr/bin/env python3
"""run_diff_adler.py — row 531 (PREDICTIONS-T-ADLER TA4): T's term for zlib's adler32_z under the reference S1 interpreter, against
the NATIVE adler32_z (object-ADLER/adler32_z.c + main_adler.c, clang -O0), on random inputs.

usage: run_diff_adler.py [--n 400] [--seed 20261201] [--mutant PATH_TO_llvm2s1.py]   (rc 0 all agree, 1 any differ)
T runs in `--layer --no-default` mode on object-ADLER/adler32_z.O0.ll. The interpreter gets ARG_adler, ARG_len and the region
`buf` = cap 0 holding the input bytes (R = {0: max(len, 1)}). Inputs: 20 with len in [NMAX, NMAX + 600] (NMAX = 5552), the rest
with len in {0, 1, 2, 15, 16, 17} or uniform in [0, 200]; adler uniform in [0, 2^32). A check is validated by its ability to fail:
with --mutant on a T whose moving slot never moves (C1 off), it must report differences.
"""
import importlib.util, os, random, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
objd = os.path.join(here, '..', '..', 'object-ADLER')
args = sys.argv[1:]
N = int(args[args.index('--n') + 1]) if '--n' in args else 400
seed = int(args[args.index('--seed') + 1]) if '--seed' in args else 20261201
tpath = args[args.index('--mutant') + 1] if '--mutant' in args else os.path.join(here, '..', 'llvm2s1.py')
spec = importlib.util.spec_from_file_location('T', tpath); T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
# row 536 (PREDICTIONS-T-MOVECHK MC6): --movechk runs T's moving-slot probe; the summary below splits the failures by len
mck = {'movechk': True} if '--movechk' in args else {}
prog = T.translate(open(os.path.join(objd, 'adler32_z.O0.ll')).read(), layer=True, nodefault=True, **mck)[0]
rnd = random.Random(seed)
NMAX = 5552
cases = []
for k in range(N):
    if k < 20:
        L = rnd.randrange(NMAX, NMAX + 601)
    elif k < 80:
        L = (0, 1, 2, 15, 16, 17)[k % 6]
    else:
        L = rnd.randrange(0, 201)
    cases.append((rnd.randrange(2 ** 32), [rnd.randrange(256) for _ in range(L)]))
# row 531 Add. 1 (evidence READ-531 F2): three FIXED edge inputs after the random ones: `if (len)` false at an exact multiple of
# NMAX, and the outer loop run twice
for L in (NMAX, 2 * NMAX, 2 * NMAX + 17):
    cases.append((rnd.randrange(2 ** 32), [rnd.randrange(256) for _ in range(L)]))
N = len(cases)
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, 'adler_native')
    subprocess.run(['clang', '-O0', '-o', exe, os.path.join(here, 'main_adler.c'), os.path.join(objd, 'adler32_z.c')], check=True)
    inp = ''.join('%d %d %s\n' % (a, len(bs), ' '.join(map(str, bs))) for a, bs in cases)
    out = subprocess.run([exe], input=inp, capture_output=True, text=True, check=True).stdout.split()
if len(out) != N:
    print('run_diff_adler: native printed %d results for %d inputs' % (len(out), N)); sys.exit(1)
agree = 0
big = 0
byl = [[0, 0], [0, 0], [0, 0]]   # per len class (0, 1, >= 2): [differ, of them stuck at a load fault at i = len]
for (a, bs), nat in zip(cases, out):
    r = T.interp(prog, {'adler': a, 'len': len(bs), 'buf': ('cap', 0)},
                 {'H': {j: b for j, b in enumerate(bs)}, 'R': {0: max(len(bs), 1)}}, fuel=10 ** 8)
    got = r[1][2] if r[0] == 'done' and r[1][0] == 'bits' else None
    ok = got == int(nat)
    agree += ok
    big += ok and len(bs) >= NMAX
    cls = min(len(bs), 2)
    if not ok:
        byl[cls][0] += 1
        byl[cls][1] += r[0] == 'stuck' and ('load index fault p=0 i=%d' % len(bs)) in r[1]
    if not ok and N - agree <= 5:
        print('DIFFER adler=%d len=%d: T %r, native %s' % (a, len(bs), r[:2], nat))
nbig = sum(len(bs) >= NMAX for _, bs in cases)
print('run_diff_adler: %d/%d agree (%d of the %d with len >= NMAX agree); T=%s%s' % (agree, N, big, nbig, os.path.relpath(tpath, here),
                                                                                  ' --movechk' if mck else ''))
pop = [sum(min(len(bs), 2) == c for _, bs in cases) for c in range(3)]
print('run_diff_adler: differ by len: len 0: %d of %d; len 1: %d of %d; len >= 2: %d of %d; of all that differ, %d stuck at a load fault '
      'at i = len' % (byl[0][0], pop[0], byl[1][0], pop[1], byl[2][0], pop[2], sum(b[1] for b in byl)))
sys.exit(0 if agree == N else 1)
