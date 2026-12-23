#!/usr/bin/env python3
"""crc_fast.py WORK: crc32_z after the pass of FieldReads.lean, run on the 693 runs of crc_test.py (PREDICTIONS-FIELD-READS.md, PO6 and PO7): on the processor
(Rosetta 2 on an Apple-silicon Mac) and in the interpreter that counts, steps_crc.c, against the proved 3458 + 296 * len; then a million bytes, the old program
and the new one in turn. Writes S4-CRC-FAST-STEPS.tsv (compared with the committed one if it is there). Exit 0 iff all holds."""
import os, statistics, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.dont_write_bytecode = True
import crc_test as C

work = sys.argv[1]
NEW, OLD = [(f'{here}/image/{n}.P.bin', f'{here}/image/{n}.sites.tsv') for n in ('crc32_z_fast', 'crc32_z')]


def bound(n):
    return 3458 + 296 * n


def count(image, sites, J, k):
    def part(i):
        w = f'{work}/part{i}'
        os.makedirs(w, exist_ok=True)
        with open(f'{w}/jobs.bin', 'wb') as f:
            for _, crc, b in J[i::k]:
                f.write(C.struct.pack('<QQQ', crc, len(b), 0) + b)
        r = subprocess.run([f'{work}/steps_crc', image, sites, f'{work}/table.txt', f'{w}/jobs.bin'], capture_output=True, text=True)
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
native = C.call(work, *NEW, J)
rows, err = count(*NEW, J, 4)
assert rows, err
same = sum(a[:6] == b[:6] for a, b in zip(rows, native))
bad = C.wrong(J, native)
st = [(len(b), int(r[6])) for (_, _, b), r in zip(J, rows)]
over = sum(s > bound(n) for n, s in st)
kept = sum(r[5] != '1' for r in native)
print(f'PO6 runs {len(J)}; not zlib\'s value: {bad}; the interpreter\'s record is the processor\'s: {same}; above the bound: {over}; changed the buffer or the table: {kept}')
big = [s / bound(n) for n, s in st if n >= 1000]
print(f'  {sum(s for _, s in st)} instructions; from 1,000 bytes on {min(big):.4f} to {max(big):.4f} of the bound; the million bytes {st[-1][1]}')
print('  most room used (ENV, STACK bytes):', max(int(r[3]) for r in native), max(int(r[4]) for r in native))
table = 'run\tlen\tinstructions\tbound\n' + ''.join(f'{i}\t{n}\t{s}\t{bound(n)}\n' for i, (n, s) in enumerate(st))
with open(f'{work}/S4-CRC-FAST-STEPS.tsv', 'w') as f:
    f.write(table)
keep = f'{here}/S4-CRC-FAST-STEPS.tsv'
eq = not os.path.exists(keep) or open(keep).read() == table
print('  the committed table is this one' if os.path.exists(keep) and eq else '  no committed table' if eq else '  THE COMMITTED TABLE DIFFERS')
t = {'old': [], 'new': []}
for _ in range(5):                                  # in turn, so that a busy moment of the machine meets both
    for k, w in (('old', OLD), ('new', NEW)):
        r = C.call(work, *w, [J[-1]])
        assert C.wrong([J[-1]], r) == 0
        t[k].append(float(r[0][6]) / 1000)
m = {k: statistics.median(v) for k, v in t.items()}
print(f'PO7 a million bytes, milliseconds, the middle of 5: old {m["old"]:.1f} ({min(t["old"]):.1f} to {max(t["old"]):.1f}), new {m["new"]:.1f} ({min(t["new"]):.1f} to {max(t["new"]):.1f}); {m["old"] / m["new"]:.2f} times')
ok = bad == 0 and same == len(J) and over == 0 and kept == 0 and eq
print('CRC-FAST-END', 'ok' if ok else 'NOT AS PREDICTED')
sys.exit(not ok)
