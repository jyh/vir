#!/usr/bin/env python3
"""crc_test.py pairs OUT            the (crc, len) pairs that the test uses, for EmitCrc.lean
crc_test.py sites LISTING DIFF OUT  the two fields to patch, from Lean's own lists; refuses if any pair's program differs anywhere else
crc_test.py run WORK IMAGE SITES    run every buffer and compare with zlib's crc32; then the controls CBX2 to CBX4. Exit 0 iff the results are the recorded ones
The population is PREDICTIONS-S4-CRC32.md's CB3. The table in memory is the one in the theorem's premise, read from Brownfield/TL_crc32_cv.lean."""
import collections, os, random, re, struct, subprocess, sys, time, zlib

here = os.path.dirname(os.path.abspath(__file__))
BASE = 0x200000000000
TABLE = [int(x) for x in re.search(r'def tl_crc32_cv_crc_table_init : List Int := \[([^\]]*)\]', open(f'{here}/../Brownfield/TL_crc32_cv.lean', encoding='utf-8').read())[1].split(',')]
assert len(TABLE) == 256


def jobs():
    """[(class, crc, buffer)]"""
    r = random.Random(986)
    out = []
    for n in range(41):
        kinds = {'zeros': bytes(n), 'ones': b'\xff' * n, 'ramp': bytes(48 + i % 75 for i in range(n)), 'random': r.randbytes(n)}
        out += [(f'short {k}', crc, b) for crc in (0, 1, 0xffffffff) for k, b in kinds.items()]
    out += [('random length', r.getrandbits(32), r.randbytes(r.randrange(41, 5001))) for _ in range(200)]
    return out + [('a million', 0, r.randbytes(10 ** 6))]


def pairs():
    return list(dict.fromkeys((c, len(b)) for _, c, b in jobs()))


def sites(listing, diff, out):
    rows = [l.rstrip('\n').split('\t') for l in open(diff)]
    assert [(int(a), int(b)) for a, b, *_ in rows] == pairs(), 'the pairs are not the test\'s'
    c0, n0 = pairs()[0]
    at = collections.Counter()
    for a, b, *d in rows:
        want = [v for v, v0 in ((int(a), c0), (int(b), n0)) if v != v0]
        assert len(d) == len(want), ('differs elsewhere', a, b, d)
        for x, v in zip(d, want):
            p, q, ln, text = x.split('|')
            assert p == q and ln == '10' and text == f'movabs rax, {v}', ('another kind of difference', x)
            at[int(p), 'crc' if v == int(a) and x is d[0] and int(a) != c0 else 'len'] += 1
    addr = {k: {p for p, w in at if w == k} for k in ('crc', 'len')}
    assert all(len(s) == 1 for s in addr.values()), addr
    L = {int(l.split('\t')[1]): l.split('\t')[3] for l in open(listing, encoding='utf-8') if l.startswith('P\t')}
    with open(out, 'w') as f:
        for k, v in (('crc', c0), ('len', n0)):
            p, = addr[k]
            assert L[p] == f'movabs rax, {v}', (k, L[p])
            f.write(f'{k} {p - BASE + 2} {v}\n')                  # 48 B8, then the 8 bytes
    print(f'CB2 {len(rows)} programs; each differs from the first one only at', ', '.join(f'{k}: {next(iter(s))} ({at[next(iter(s)), k]} times)' for k, s in addr.items()))


def call(work, image, sites, J, add=0, bad=()):
    with open(f'{work}/jobs.bin', 'wb') as f:
        for _, crc, b in J:
            f.write(struct.pack('<QQQ', crc, len(b), add) + b)
    with open(f'{work}/table.txt', 'w') as f:
        f.write(' '.join(map(str, TABLE)) + '\n')
    r = subprocess.run([f'{work}/run_crc', image, sites, f'{work}/table.txt', f'{work}/jobs.bin', *map(str, bad)], capture_output=True, text=True)
    rows = [l.split('\t') for l in r.stdout.splitlines()]
    assert r.returncode == 0 and len(rows) == len(J), (r.returncode, len(rows), r.stderr[:200])
    return rows


def wrong(J, rows):
    return sum(not (v == 'DONE' and r13 == '1' and int(x) == zlib.crc32(b, c)) for (_, c, b), (v, r13, x, *_) in zip(J, rows))


def main(work, image, sites):
    os.makedirs(work, exist_ok=True)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', f'{here}/run_crc.c', '-o', f'{work}/run_crc'], check=True)
    J = jobs()
    rows = call(work, image, sites, J)
    bad = wrong(J, rows)
    print(f'CB3 runs {len(J)}, {sum(len(b) for *_, b in J)} bytes; verdicts {dict(collections.Counter(r[0] for r in rows))}; not zlib\'s value: {bad}; zlib {zlib.ZLIB_RUNTIME_VERSION}')
    for (k, c, b), r in [x for x in zip(J, rows) if wrong(*zip(x))][:5]:
        print('   ', k, c, len(b), r)
    room = collections.defaultdict(set)
    for (_, _, b), r in zip(J, rows):
        room[r[3], r[4]].add(len(b))
    print('CB4 room used (ENV, STACK bytes): lengths', '; '.join(f'{e}, {s}: {min(v)}..{max(v)} ({len(v)})' for (e, s), v in sorted(room.items(), key=lambda x: min(x[1]))[:8]), f'; {len(room)} different')
    flat = len({k for k, v in room.items() if max(v) >= 16}) == 1
    moved = sum(r[5] != '1' for r in rows)
    print(f'CB5 runs that changed the buffer or the table: {moved}')
    big = J[-1][2]
    t0 = time.perf_counter()
    for _ in range(20):
        zlib.crc32(big)
    native = (time.perf_counter() - t0) / 20
    ours = float(rows[-1][6]) / 1e6
    print(f'CB6 {len(big)} bytes: {ours:.3f} s, the system\'s zlib {native * 1e6:.0f} microseconds, {ours / native:.0f} times')
    few = J[::7]
    img = bytearray(open(image, 'rb').read())
    img[img.index(b'\x0f\x82') + 1] = 0x83                           # the first `jb` becomes `jae`
    open(f'{work}/mutant.bin', 'wb').write(img)
    m2 = wrong(few, call(work, f'{work}/mutant.bin', sites, few))
    m3 = wrong(few, call(work, image, sites, few, bad=(255,)))
    m4 = wrong(few, call(work, image, sites, few, add=1))
    print(f'CBX2 one byte of the code changed: wrong on {m2} of {len(few)}; CBX3 table entry 255 wrong: {m3}; CBX4 len + 1 in the code: {m4}')
    ok = bad == 0 and moved == 0 and m2 > 0 and m3 > 0 and m4 > 0
    print('S4-CRC-RUN-END', 'ok' if ok else 'NOT OK', '' if flat else '(the room is not the same at every length from 16 on)')
    return 0 if ok else 1


if __name__ == '__main__':
    if sys.argv[1] == 'pairs':
        open(sys.argv[2], 'w').writelines(f'{a}\t{b}\n' for a, b in pairs())
        print('pairs', len(pairs()), 'runs', len(jobs()))
    elif sys.argv[1] == 'sites':
        sites(*sys.argv[2:])
    else:
        sys.exit(main(*sys.argv[2:]))
