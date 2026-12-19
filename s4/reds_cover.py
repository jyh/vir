#!/usr/bin/env python3
"""reds_cover.py RUN86 WORKDIR: RC4 of PREDICTIONS-S4-ROUTER-COVER.md. Each of the eight conditional jumps that only the second population turns
is replaced by a no-op of its length in a copy of the router's image. Counts the worlds whose row in the table changes, in each population.
Predicted: none in the first, at least 4 in the second. Reads out/worlds.tsv, out/worlds-2.tsv, the committed tables and the listing's
addresses from JUMPS below, checked against the bytes of the image. At most 3 runs at a time. Exit 0 iff all eight are as predicted."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
run86, work = sys.argv[1:]
os.makedirs(work, exist_ok=True)
img = open(f'{here}/image/router.P.bin', 'rb').read()
# the instruction's number in the listing, its offset in the image, the opcode (0f 80 jo, 0f 88 js, 0f 8d jge)
JUMPS = [(353, 1490, 0x80), (384, 1632, 0x88), (386, 1641, 0x8d), (593, 2562, 0x80), (598, 2583, 0x80), (603, 2603, 0x80),
         (685, 2966, 0x80), (690, 2987, 0x80)]
NOP6 = bytes.fromhex('660f1f440000')
POPS = [('worlds.tsv', 'S4-ROUTER-RUN.tsv'), ('worlds-2.tsv', 'S4-ROUTER-RUN-2.tsv')]
TABLE = {w: [l.split('\t') for l in open(f'{here}/{t}', encoding='utf-8')][1:] for w, t in POPS}


def changed(job):
    (num, off, op), w = job
    assert img[off:off + 2] == bytes([0x0f, op]), (num, img[off:off + 6].hex())
    f = f'{work}/cover-{num}.bin' if w == 'worlds.tsv' else f'{work}/cover-{num}-2.bin'
    open(f, 'wb').write(img[:off] + NOP6 + img[off + 6:])
    r = subprocess.run([run86, f, f'{here}/out/{w}', '65520', '65528'], capture_output=True, text=True)
    assert r.returncode == 0, (num, r.stderr[-300:])
    rows = [l.split('\t') for l in r.stdout.splitlines()]
    assert [x[0] for x in rows] == [t[0] for t in TABLE[w]]
    # the table has the runner's columns with the class after the name; the room figures are left out
    bad = [x[0] for x, t in zip(rows, TABLE[w]) if x[1:6] != t[2:7] or x[9:] != t[10:13]]
    return bad


with ThreadPoolExecutor(3) as ex:
    out = list(ex.map(changed, [(j, w) for j in JUMPS for w, _ in POPS]))
ok = True
for i, (num, off, op) in enumerate(JUMPS):
    a, b = out[2 * i], out[2 * i + 1]
    good = not a and len(b) >= 4
    ok &= good
    print('RC4', 'as predicted ' if good else 'NOT PREDICTED', f'jump {num}: {len(a)} of {len(TABLE["worlds.tsv"])} rows change, and {len(b)} of '
          f'{len(TABLE["worlds-2.tsv"])}, in', sorted({x.rsplit('-', 1)[0] for x in b}))
print('COVER-REDS-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
