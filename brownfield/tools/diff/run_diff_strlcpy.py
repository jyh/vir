#!/usr/bin/env python3
"""run_diff_strlcpy.py — row 535 (PREDICTIONS-T-STRLCPY SL5): T's term for OpenBSD strlcpy under the reference S1 interpreter, against
the NATIVE strlcpy (object-STRLCPY/strlcpy.c + main_strlcpy.c, clang -O0, renamed bf_strlcpy so libc's is never linked).

usage: run_diff_strlcpy.py [--n 400] [--seed 20261201] [--movechk] [--mutant PATH_TO_llvm2s1.py]   (rc 0 all agree, 1 any differ)
T runs in `--layer --no-default` (and `--movechk` if given) on object-STRLCPY/strlcpy.O0.ll. dst is region cap 0 of D cells, cell j
preset to (7 j + 3) mod 256; src is the region after it, of EXACTLY slen + 1 cells (the string's bytes in 1..255 and its NUL), so
every scan ends one past the region's last cell. dsize <= D (the caller's precondition). An input agrees when the return value AND
every dst cell equal the native run's. Inputs: slen in 0..40 and D in 1..50, with dsize at 0, 1, slen, slen + 1, D and random.
"""
import importlib.util, os, random, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
objd = os.path.join(here, '..', '..', 'object-STRLCPY')
args = sys.argv[1:]
N = int(args[args.index('--n') + 1]) if '--n' in args else 400
seed = int(args[args.index('--seed') + 1]) if '--seed' in args else 20261201
tpath = args[args.index('--mutant') + 1] if '--mutant' in args else os.path.join(here, '..', 'llvm2s1.py')
spec = importlib.util.spec_from_file_location('T', tpath); T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
mck = {'movechk': True} if '--movechk' in args else {}
prog = T.translate(open(os.path.join(objd, 'strlcpy.O0.ll')).read(), layer=True, nodefault=True, **mck)[0]
rnd = random.Random(seed)
cases = []
for k in range(N):
    slen = rnd.randrange(0, 41)
    D = rnd.randrange(1, 51)
    pick = [0, 1, slen, slen + 1, D, rnd.randrange(0, D + 1)][k % 6]
    cases.append((D, min(pick, D), [rnd.randrange(1, 256) for _ in range(slen)]))
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, 'strlcpy_native')
    subprocess.run(['clang', '-O0', '-fno-builtin', '-Dstrlcpy=bf_strlcpy', '-o', exe, os.path.join(here, 'main_strlcpy.c'),
                    os.path.join(objd, 'strlcpy.c')], check=True)
    inp = ''.join('%d %d %d %s\n' % (D, ds, len(s), ' '.join(map(str, s))) for D, ds, s in cases)
    out = subprocess.run([exe], input=inp, capture_output=True, text=True, check=True).stdout.strip().split('\n')
if len(out) != len(cases):
    print('run_diff_strlcpy: native printed %d lines for %d inputs' % (len(out), len(cases))); sys.exit(1)
agree = trunc = 0
for (D, ds, s), nat in zip(cases, out):
    nv = [int(x) for x in nat.split()]
    H = {j: (7 * j + 3) % 256 for j in range(D)}
    H.update({D + j: b for j, b in enumerate(s + [0])})
    r = T.interp(prog, {'dst': ('cap', 0), 'src': ('cap', D), 'dsize': ds}, {'H': H, 'R': {0: D, D: len(s) + 1}}, fuel=10 ** 7)
    ok = r[0] == 'done' and r[1] == ('bits', 64, nv[0]) and [r[3]['H'][j] for j in range(D)] == nv[1:]
    agree += ok
    trunc += ok and ds <= len(s)
    if not ok and len(cases) - agree <= 5:
        print('DIFFER D=%d dsize=%d slen=%d: T %r, native %s' % (D, ds, len(s), r[:2], nat[:80]))
print('run_diff_strlcpy: %d/%d agree (%d of the %d truncating inputs, dsize <= slen); T=%s%s'
      % (agree, len(cases), trunc, sum(ds <= len(s) for _, ds, s in cases), os.path.basename(tpath), ' --movechk' if mck else ''))
sys.exit(0 if agree == len(cases) else 1)
