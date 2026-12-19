#!/usr/bin/env python3
"""Run the assembled DEFLATE program on X5's 313 streams and compare with zlib 1.4 (PREDICTIONS-S4-DEFLATE.md, SF4-SF6, SR4, SR5).
usage: score.py RUN86 ZINFLATE P.bin H.bin WORKDIR OUT.tsv [--only-lit0] [--flip-expected NAME]
RUN86 is run.c built for x86-64; ZINFLATE is ../deflate/x5/zinflate.c built against the pinned zlib 1.4 (Addendum A2).
The population is X5's: MANIFEST rows of class i, ii, iii, and ADDENDUM-A1, each input checked against its sha256. OUTMAX = 2^26 as
in X5's driver. --flip-expected changes one byte of one expected output (SR5). rc 0 iff every stream was run and SF4, SF5 and SF6 hold."""
import hashlib, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

a = [x for x in sys.argv[1:] if not x.startswith('--')]
flip = sys.argv[sys.argv.index('--flip-expected') + 1] if '--flip-expected' in sys.argv else None
if flip:
    a.remove(flip)
run86, zinf, pbin, hbin, work, out = a
here = os.path.dirname(os.path.abspath(__file__))
data = os.path.join(here, '..', 'deflate', 'corpus', 'data')
rows = [l.rstrip('\n').split('\t') for f in ('MANIFEST.tsv', 'ADDENDUM-A1.tsv') for l in open(os.path.join(data, f))]
pop = [r for r in rows if len(r) == 5 and r[1] in ('i', 'ii', 'iii')]
paths = {}
for name, _, _, sha, _ in pop:
    p = os.path.join(data, 'mutations' if name.startswith(('iii-flip-', 'iii-trunc-')) else '', name + '.bin')
    assert hashlib.sha256(open(p, 'rb').read()).hexdigest() == sha, ('input hash', name)
    paths[name] = p
x5 = {r[0]: r for r in (l.rstrip('\n').split('\t') for l in open(os.path.join(here, '..', 'deflate', 'x5', 'X5-RUN-1.tsv')))}
del x5['name']
assert set(x5) == set(paths), 'population differs from X5 run 1'
lits = ['0'] if '--only-lit0' in sys.argv else ['0', '1']
os.makedirs(work + '/z', exist_ok=True)
os.makedirs(work + '/n', exist_ok=True)


def oracle(n):
    r = subprocess.run([zinf, paths[n], f'{work}/z/{n}.bin'], capture_output=True, text=True)
    assert r.returncode == 0 and r.stdout.strip(), ('oracle', n, r.stderr)
    return n, r.stdout.strip()


def native(k):
    jobs = [(n, l) for n in paths for l in lits][k::3]
    with open(f'{work}/jobs{k}.tsv', 'w') as f:
        for n, l in jobs:
            f.write(f'{n}\t{paths[n]}\t{l}\t{1 << 26}\n')
    r = subprocess.run([run86, pbin, hbin, 'x', f'{work}/n', f'{work}/jobs{k}.tsv'], capture_output=True, text=True)
    assert r.returncode == 0, ('runner', r.returncode, r.stdout[-200:], r.stderr[-200:])
    return [l.split('\t') for l in r.stdout.splitlines()]


with ThreadPoolExecutor(3) as ex:
    Z = dict(ex.map(oracle, paths))
    N = {(r[0], r[1]): r[2:] for part in ex.map(native, range(3)) for r in part}
assert set(N) == {(n, l) for n in paths for l in lits}, 'a stream was not run'
T, dis, res = [], {l: [] for l in lits}, []
for n in paths:
    zok = Z[n].startswith('ACCEPT')
    zb = open(f'{work}/z/{n}.bin', 'rb').read() if zok else None
    if n == flip:
        assert zb, 'the flipped stream needs an output'
        zb = bytes([zb[0] ^ 1]) + zb[1:]
    for l in lits:
        v, m, reason, env, stk = N[n, l]
        if v not in ('DONE', 'REJECT'):
            c = v
        elif (v == 'DONE') != zok:
            c = 'VERDICT'
        elif zok and open(f'{work}/n/{n}.{l}.bin', 'rb').read() != zb:
            c = 'BYTES'
        else:
            c = 'AGREE'
        if c != 'AGREE':
            dis[l].append(n)
        T.append([n, x5[n][1], l, Z[n].split(' (')[0], v, m, reason, env, stk, c])
with open(out, 'w') as f:
    f.write('name\tclass\tlit\tzlib\tnative\tm\treason\tenv_bytes\tstack_bytes\tcompare\n')
    f.writelines('\t'.join(t) + '\n' for t in T)
other = sorted({t[4] for t in T} - {'DONE', 'REJECT'})
print('streams', len(paths), 'runs', len(T), 'zlib ACCEPT', sum(z.startswith('ACCEPT') for z in Z.values()),
      'bytes out', sum(int(t[5]) for t in T if t[2] == '0' and t[4] == 'DONE'))
print('SF4 lit=0: agree', len(paths) - len(dis['0']), 'of', len(paths), 'disagree', dis['0'][:5])
ok = not dis['0'] and not other
if '1' in lits:
    want = sorted(n for n in x5 if x5[n][4] != 'AGREE')
    print('SF5 lit=1: disagree', len(dis['1']), "; the same streams as X5 run 1's", len(want), ':', sorted(dis['1']) == want)
    ok = ok and sorted(dis['1']) == want
print('SF6 exits other than DONE and REJECT:', other, '; deepest ENV', max(int(t[7]) for t in T), 'bytes, deepest STACK', max(int(t[8]) for t in T), 'bytes, of 65536 each')
print('SCORE-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
