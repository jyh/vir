#!/usr/bin/env python3
"""steps_crc.py WORK: how many instructions the assembled crc32_z takes, against the proved 22247 + 939 * len (PREDICTIONS-STEPS-CRC32.md, NS7).
The population is crc_test.py's, 693 runs. Each run is made twice: by run_crc.c on a processor (Rosetta 2 on an Apple-silicon Mac) and by the interpreter
steps_crc.c, and the two must leave the same record. Writes S4-CRC-STEPS.tsv (compared with the committed one if it is there). Exit 0 iff all holds."""
import collections, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.dont_write_bytecode = True
import crc_test as C

work = sys.argv[1]
IMG, SITES = f'{here}/image/crc32_z.P.bin', f'{here}/image/crc32_z.sites.tsv'


def bound(n):
    return 22247 + 939 * n


def shape(n):
    """The count that the price of each step adds up to, along the path that a length n takes."""
    return 6798 + 7512 * (n // 8) + 3146 * (n % 8)


def count(image, J, k):
    """The interpreter on the jobs J, split in k parts that run side by side."""
    def part(i):
        w = f'{work}/part{i}'
        os.makedirs(w, exist_ok=True)
        with open(f'{w}/jobs.bin', 'wb') as f:
            for _, crc, b in J[i::k]:
                f.write(C.struct.pack('<QQQ', crc, len(b), 0) + b)
        r = subprocess.run([f'{work}/steps_crc', image, SITES, f'{work}/table.txt', f'{w}/jobs.bin'], capture_output=True, text=True)
        return r.returncode, r.stdout.splitlines(), r.stderr[:200]
    with ThreadPoolExecutor(k) as p:
        res = list(p.map(part, range(k)))
    if any(rc for rc, *_ in res):
        return None, [e for rc, _, e in res if rc]
    rows = [None] * len(J)
    for i, (_, out, _) in enumerate(res):
        rows[i::k] = [l.split('\t') for l in out]
    return rows, []


os.makedirs(work, exist_ok=True)
arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
subprocess.run(['cc', *arch, '-O1', '-Wall', f'{here}/run_crc.c', '-o', f'{work}/run_crc'], check=True)
subprocess.run(['cc', '-O2', '-Wall', f'{here}/steps_crc.c', '-o', f'{work}/steps_crc'], check=True)
J = C.jobs()
native = C.call(work, IMG, SITES, J)
rows, err = count(IMG, J, 4)
assert rows, err
same = sum(a[:6] == b[:6] for a, b in zip(rows, native))
zl = sum(r[0] == 'DONE' and int(r[2]) == C.zlib.crc32(b, c) for (_, c, b), r in zip(J, rows))
st = [(len(b), int(r[6])) for (_, _, b), r in zip(J, rows)]
over = [x for x in st if x[1] > bound(x[0])]
print(f'NS7 runs {len(J)}; the same record as the processor: {same}; zlib\'s value: {zl}; instructions {sum(s for _, s in st)}; above the bound: {len(over)}')
ratio = {k: [s / bound(n) for n, s in st if lo <= n <= hi] for k, (lo, hi) in {'0 to 40': (0, 40), '41 to 999': (41, 999), 'from 1,000': (1000, 10 ** 9)}.items()}
for k, v in ratio.items():
    print(f'  length {k}: {len(v)} runs, {min(v):.4f} to {max(v):.4f} of the bound')
off = collections.Counter(shape(n) - s for n, s in st)
print(f'  the price of the path, 6798 + 7512 (len / 8) + 3146 (len % 8), less the count: {len(off)} different values, {min(off)} to {max(off)}')
table = ''.join(f'{i}\t{n}\t{s}\t{bound(n)}\n' for i, (n, s) in enumerate(st))
with open(f'{work}/S4-CRC-STEPS.tsv', 'w') as f:
    f.write('run\tlen\tinstructions\tbound\n' + table)
kept = f'{here}/S4-CRC-STEPS.tsv'
eq = not os.path.exists(kept) or open(kept).read() == open(f'{work}/S4-CRC-STEPS.tsv').read()
print('  the committed table is this one' if os.path.exists(kept) and eq else '  no committed table' if eq else '  THE COMMITTED TABLE DIFFERS')
# a control: one byte of the machine code changed, the condition of the first jump below (CBX1's byte)
b = bytearray(open(IMG, 'rb').read())
b[b.index(b'\x0f\x82') + 1] = 0x83
open(f'{work}/m.bin', 'wb').write(b)
m, e = count(f'{work}/m.bin', J[:40], 1)
seen = m is None or sum(x != y for x, y in zip(m, rows[:40])) > 0
print('  control, one byte changed:', 'the interpreter stops, ' + e[0].strip() if m is None else f'{sum(x != y for x, y in zip(m, rows[:40]))} of 40 records differ')
ok = same == len(J) == zl and not over and min(ratio['from 1,000']) >= 0.94 and eq and seen
print('STEPS-CRC-END', 'ok' if ok else 'NOT AS PREDICTED')
sys.exit(not ok)
