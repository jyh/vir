#!/usr/bin/env python3
"""steps_sudo.py WORK: how many instructions sudo's compiled fixed loop takes, against the proved 19271 + 19187 * Z (PREDICTIONS-S4-SUDO-STEPS.md, SZ1 to SZ4).
The inputs are sudo_test.py's 1,003 and six long ones. Each run is made twice: by run_sudo.c on a processor (Rosetta 2 on an Apple-silicon Mac) and by the interpreter steps_sudo.c, and
the two must leave the same record. Writes S4-SUDO-STEPS.tsv (compared with the committed one if it is there). Exit 0 iff all holds."""
import os, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.dont_write_bytecode = True
import sudo_test as T

work = sys.argv[1]
IMG, SITES = f'{here}/image/sudo-fixedj.P.bin', f'{here}/image/sudo-fixedj.sites.tsv'
A, RATE, A_LF = 19271, 19187, 22121      # unesc_x86j_steps_z, and unesc_x86j_steps, which has from's length for Z


def zof(x):
    """the bytes that the k arguments and their NULs occupy"""
    size, k, m = x
    z = 0
    for _ in range(k):
        z = m.index(b'\0', z) + 1
    return z


def jobs(X, path):
    with open(path, 'wb') as f:
        for size, k, m in X:
            f.write(struct.pack('<QQQ', size, k, len(m)) + m)


def go(exe, image, X, parts):
    """the program on the inputs, split in parts that run side by side: (rows, None) or (None, what stopped it)"""
    def part(i):
        p = f'{work}/{os.path.basename(exe)}-{os.path.basename(image)}-{i}.jobs'
        jobs(X[i::parts], p)
        r = subprocess.run([exe, image, SITES, p], capture_output=True, text=True)
        return r.returncode, [l.split('\t') for l in r.stdout.splitlines()], r.stderr[:200]
    with ThreadPoolExecutor(parts) as pool:
        res = list(pool.map(part, range(parts)))
    if any(rc for rc, *_ in res):
        return None, [e for rc, _, e in res if rc][0].strip()
    rows = [None] * len(X)
    for i, (_, out, _) in enumerate(res):
        rows[i::parts] = out
    return rows, None


def core(name):
    s = open(f'{here}/{name}', encoding='utf-8').read()
    return s[s.index('enum { MOV, LEA'):s.index('int main(int argc')]


os.makedirs(work, exist_ok=True)
L = core('steps_sudo.c').split('\n')
more = [l for l in L if l.endswith('/* + */')]
text = '\n'.join(l for l in L if l not in more) == core('steps_crc.c') and len(more) == 4 and core('steps_crc.c').count('\n') > 80
print(f'the decoder and the rules are steps_crc.c\'s but for {len(more)} marked lines (shl and sar by a constant):', text)
arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
subprocess.run(['cc', *arch, '-O1', '-Wall', f'{here}/run_sudo.c', '-o', f'{work}/run_sudo'], check=True)
subprocess.run(['cc', '-O2', '-Wall', f'{here}/steps_sudo.c', '-o', f'{work}/steps_sudo'], check=True)
I = T.inputs()
short = len(I)
pair = b'\\\t'
I.update({'long-letters': T.packed([b'a' * 200]), 'long-100pairs': T.packed([pair * 100]), 'long-150pairs': T.packed([pair * 150]), 'long-200pairs': T.packed([pair * 200]),
          'long-backslashes': T.packed([b'\\' * 200]), 'long-4x50pairs': T.packed([pair * 50] * 4)})
names, X = list(I), list(I.values())
native, e1 = go(f'{work}/run_sudo', IMG, X, 4)
rows, e2 = go(f'{work}/steps_sudo', IMG, X, 4)
assert native and rows, (e1, e2)
assert all(len(r) == 8 for r in rows) and all(len(r) == 7 for r in native)
same = sum(a[:7] == b for a, b in zip(rows, native))
print(f'SZ1 inputs {len(X)} ({short} short): the same record as the processor: {same}')
R = []
for n, x, r in zip(names, X, rows):
    size, k, m = x
    z, s = zof(x), int(r[7])
    R.append((n, size, k, len(m), z, r[0], s, A + RATE * z, A_LF + RATE * len(m)))
app = [r for r in R if r[1] >= 1]
over = [r for r in app if r[6] > r[7]]
print(f'SZ2 the bound applies to {len(app)} (size at least 1); above it: {len(over)}; instructions in all {sum(r[6] for r in R)}')
share = sorted(((r[6] / r[7], r) for r in app), reverse=True)
top, ms = share[0], [s for s, r in share if r[0][0] != 'l']
print(f'SZ3 the largest share of the bound: {top[0]:.4f}, {top[1][0]} (Z {top[1][4]}, {top[1][6]} of {top[1][7]}); of the short inputs {ms[0]:.4f}, the median {ms[len(ms) // 2]:.4f}, the least {ms[-1]:.4f}')
for s, r in share:
    if r[0][0] == 'l':
        print(f'    {r[0]}: Z {r[4]}, {r[6]} instructions, {s:.4f} of the bound')
lf = sum(r[8] < r[7] for r in app)
sl = max(r[6] / r[8] for r in app)
print(f'    the bound in from\'s length is the smaller one on {lf}; the largest share of it is {sl:.4f}')
pairs = pair in I[top[1][0]][2] or b'\\' in I[top[1][0]][2]
half = sum(r[6] > A + RATE // 2 * r[4] for r in app)
b = bytearray(open(IMG, 'rb').read())
b[b.index(b'\x0f\x82') + 1] = 0x83
open(f'{work}/m.bin', 'wb').write(b)
m, e = go(f'{work}/steps_sudo', f'{work}/m.bin', X[:40], 1)
seen = m is None or any(x != y for x, y in zip(m, rows[:40]))
print(f'SZ4 with half the rate {half} runs are above; one byte of the code changed:', f'the interpreter stops, {e}' if m is None else f'{sum(x != y for x, y in zip(m, rows[:40]))} of 40 records differ')
table = 'input\tsize\tk\tfrom_len\tZ\tverdict\tinstructions\tbound_in_Z\tbound_in_from_len\n' + ''.join('\t'.join(map(str, r)) + '\n' for r in R)
open(f'{work}/S4-SUDO-STEPS.tsv', 'w').write(table)
kept = f'{here}/S4-SUDO-STEPS.tsv'
eq = not os.path.exists(kept) or open(kept).read() == table
print('the committed table is this one' if os.path.exists(kept) and eq else 'no committed table' if eq else 'THE COMMITTED TABLE DIFFERS')
ok = text and same == len(X) and not over and 0.5 <= top[0] <= 0.9 and pairs and not lf and half and seen and eq
print('S4-SUDO-STEPS-END', 'ok' if ok else 'NOT AS PREDICTED')
sys.exit(not ok)
