#!/usr/bin/env python3
"""SR1 and SR3: the decode comparison must go red, at the sites predicted. usage: reds_decode.py DECODE_EXE WORKDIR
SR1: the assembler text of one form gets a wrong register (`add rax, rcx` printed as `add rax, rdx`), as a printer bug would.
SR3: one byte of the assembled image is changed."""
import os, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
dec, work = sys.argv[1:3]
L = [l.rstrip('\n').split('\t') for l in open(f'{here}/out/listing.tsv', encoding='utf-8')]
start = L[0][1]


def sh(*a, ok=True):
    r = subprocess.run(a, capture_output=True, text=True)
    assert not ok or r.returncode == 0, (a, r.stderr[-400:])
    return r


def judge(name, listing, image):
    d = sh(dec, image, start, ok=False).stdout
    open(f'{work}/{name}.dec', 'w').write(d)
    r = sh(sys.executable, f'{here}/compare.py', listing, 'P', f'{work}/{name}.dec', ok=False)
    print(f'{name}: rc={r.returncode}', r.stdout.split('\n')[0])
    print('   ', r.stdout.split('\n')[1][:230])
    return r


old, new = 'add rax, rcx', 'add rax, rdx'
n = sum(1 for l in L if l[0] == 'P' and l[3] == old)
with open(f'{work}/sr1.tsv', 'w', encoding='utf-8') as f:
    for l in L:
        f.write('\t'.join([l[0], l[1], l[2], new if l[3] == old else l[3], *l[4:]] if l[0] in 'PH' else l) + '\n')
sh(sys.executable, f'{here}/asm.py', 'table', f'{work}/sr1.tsv', f'{work}/sr1.len')
sh(sys.executable, f'{here}/asm.py', 'image', f'{work}/sr1.tsv', f'{work}/sr1.len', f'{work}/sr1')
print(f'SR1 predicted: exactly {n} differ (the instances of `{old}`)')
judge('SR1', f'{work}/sr1.tsv', f'{work}/sr1.P.bin')

b = bytearray(open(f'{here}/out/deflate.P.bin', 'rb').read())
off = 30000
i = max(k for k, l in enumerate(L) if l[0] == 'P' and int(l[1]) - int(start) <= off)
b[off] ^= 0x10
open(f'{work}/sr3.bin', 'wb').write(b)
print(f'SR3 predicted: the first difference is at instruction {i} (the one that holds byte {off}: {L[i][3]})')
judge('SR3', f'{here}/out/listing.tsv', f'{work}/sr3.bin')
