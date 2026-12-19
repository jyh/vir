#!/usr/bin/env python3
"""SR4 and SR5: the run comparison must go red. usage: reds_run.py RUN86 ZINFLATE WORKDIR
SR4: the first `jge` of an index check in the image (0F 8D) becomes `jl` (0F 8C). SR5: one byte of one expected output is changed."""
import os, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
run86, zinf, work = sys.argv[1:4]
os.makedirs(work, exist_ok=True)
L = [l.rstrip('\n').split('\t') for l in open(f'{here}/out/listing.tsv', encoding='utf-8')]
P, H = f'{here}/out/deflate.P.bin', f'{here}/out/deflate.H.bin'
i = next(k for k, l in enumerate(L) if l[0] == 'P' and l[3].startswith('!jcc ge'))
o = int(L[i][1]) - int(L[0][1])
b = bytearray(open(P, 'rb').read())
assert b[o:o + 2] == b'\x0f\x8d'
b[o + 1] = 0x8c
open(f'{work}/sr4.P.bin', 'wb').write(b)
env = dict(os.environ, S4_TIMEOUT='1')


def score(name, p, *more):
    r = subprocess.run([sys.executable, f'{here}/score.py', run86, zinf, p, H, f'{work}/{name}', f'{work}/{name}.tsv', '--only-lit0', *more],
                       capture_output=True, text=True, env=env)
    print(f'{name}: rc={r.returncode}')
    print('   ' + '\n   '.join(x[:230] for x in r.stdout.splitlines()[1:]) + r.stderr[-300:])


print(f'SR4 predicted: at least 1 stream differs (instruction {i} at byte {o}: {L[i][3]} made jl)')
score('SR4', f'{work}/sr4.P.bin')
print('SR5 predicted: exactly one disagreement, the stream whose expected output is changed')
name = next(r.split('\t')[0] for r in open(f'{here}/S4-RUN-1.tsv') if r.split('\t')[2] == '0' and r.split('\t')[4] == 'DONE' and int(r.split('\t')[5]) > 0)
print('   the flipped stream is', name)
score('SR5', P, '--flip-expected', name)
