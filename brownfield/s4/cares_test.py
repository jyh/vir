#!/usr/bin/env python3
"""cares_test.py WORK DIR: the name writer of c-ares 1.11.0 as bytes, plain and with bounds checks, on every name of tools/cares_native.py in every room (row 1083, PREDICTIONS-S4-CARES.md).

usage: python3 -I -B s4/cares_test.py WORK DIR      (any cwd; WORK must not exist; DIR has cares-plain.P.bin and cares-chk.P.bin)      about ten seconds

A case is a name and a room, from 0 to |out| + 1. `out` and the answer come from the C function, compiled by clang (native_cares.c), and are compared with `enc` of tools/cares_enc_check.py, the Python copy of the Lean specification.
Every cell that is not the name's holds a pattern before the call, so the runner shows each cell that was written, a 0 too.
LIMITS: Rosetta 2, not an x86-64 processor; the names are up to 6 bytes over four values, and ten long ones; room 0 is outside of `wv_safe_iff`, `wvc_done` and `wvc_fault`, which ask for a buffer with a cell.
Exit 0 iff every prediction about the runs holds and every control fires.
"""
import collections
import os
import struct
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
tools = os.path.join(os.path.dirname(here), 'tools')
SHARDS = 6


def jobs(path, X):
    with open(path, 'wb') as f:
        for nm, room in X:
            f.write(struct.pack('<QQ', room, len(nm) + 1) + bytes(nm) + b'\0')


def cells(s):
    return {} if s == '-' else {c.split(':')[0]: int(c.split(':')[1]) for c in s.split(',')}


def call(work, image, tag, X):
    """[(verdict, words, answer0, answer1 as printed, env used, stack used, the changed cells)], SHARDS processes side by side"""
    def shard(k):
        p = os.path.join(work, 'jobs-%s-%d.bin' % (tag, k))
        jobs(p, X[k::SHARDS])
        r = subprocess.run([os.path.join(work, 'run_cares'), image, p], capture_output=True, text=True)
        rows = [l.split('\t') for l in r.stdout.splitlines()]
        assert r.returncode == 0 and len(rows) == len(X[k::SHARDS]), (tag, k, r.returncode, len(rows), r.stderr[:200])
        return [(v, n, int(a0), a1, int(e), int(st), cells(ch)) for v, n, a0, a1, e, st, ch in rows]
    out = [None] * len(X)
    with ThreadPoolExecutor(SHARDS) as e:
        for k, rows in enumerate(e.map(shard, range(SHARDS))):
            out[k::SHARDS] = rows
    return out


def main(work, d):
    sys.path.insert(0, tools)
    sys.argv = [sys.argv[0], tools]                       # cares_enc_check.py reads the folder of the tools from there
    import cares_native as CN
    from cares_enc_check import enc
    os.makedirs(work)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(here, 'run_cares.c'), '-o', os.path.join(work, 'run_cares')], check=True)
    subprocess.run(['cc', '-O0', '-w', os.path.join(here, 'native_cares.c'), os.path.join(here, '..', 'object-CARES', 'cares_encode.c'), '-o', os.path.join(work, 'native')], check=True)
    P = CN.names()
    jobs(os.path.join(work, 'names.bin'), [(nm, 0) for nm in P])
    rows = [l.split('\t') for l in subprocess.run([os.path.join(work, 'native'), os.path.join(work, 'names.bin')], capture_output=True, text=True, check=True).stdout.splitlines()]
    assert len(rows) == len(P)
    ret = [int(a) for a, _ in rows]
    wrote = [{int(i): v for i, v in cells(c).items()} for _, c in rows]
    spec = [enc(nm) for nm in P]
    agree = sum(r == (len(o) if ok else -1) and w == dict(enumerate(o)) for r, w, (o, ok) in zip(ret, wrote, spec))
    print('CB2 the C function and the specification: the same answer and the same bytes on %d of %d names; -1 on %d' % (agree, len(P), sum(r == -1 for r in ret)))
    X, at = [], []
    for i, nm in enumerate(P):
        for room in range(len(spec[i][0]) + 2):
            X.append((nm, room))
            at.append(i)
    N = len(X)
    fits = [room >= len(spec[i][0]) for (_, room), i in zip(X, at)]
    img = {p: os.path.join(d, 'cares-%s.P.bin' % p) for p in ('plain', 'chk')}
    R = {p: call(work, img[p], p, X) for p in img}

    def written(i, upto=None):
        o = spec[i][0]
        return {'u%d' % j: v for j, v in enumerate(o if upto is None else o[:upto])}

    def done(r, i):
        return r[0] == 'DONE' and r[1] == '1' and r[2] == ret[i] % 2 ** 32 and r[6] == written(i)

    def fault(r, i, room):
        return r[0] == 'FAULT' and r[6] == written(i, room)
    small = N - sum(fits)
    a = sum(done(r, i) for r, i in zip(R['plain'], at))
    b = sum(done(r, i) for r, i, f in zip(R['chk'], at, fits) if f)
    c = sum(fault(r, i, x[1]) for r, i, x, f in zip(R['chk'], at, X, fits) if not f)
    print('cases %d: `out` fits in %d, it does not in %d (of these %d with no cell at all)' % (N, sum(fits), small, sum(x[1] == 0 and not f for x, f in zip(X, fits))))
    print('CB3 plain: DONE in every room, the answer of C, the bytes of `out` from the buffer\'s start and no other cell: %d of %d' % (a, N))
    print('CB4 chk, `out` fits: the same: %d of %d' % (b, sum(fits)))
    print('CB5 chk, it does not fit: FAULT, the room full with the first bytes of `out`, no cell behind it and no other cell: %d of %d' % (c, small))
    over = sum(any(int(k[1:]) >= x[1] for k in r[6]) for r, x in zip(R['plain'], X))
    print('CB6 plain writes behind the buffer in %d cases' % over)
    own = [(nm, CN.count_p1(nm)) for nm in P]
    O = {p: call(work, img[p], 'own-' + p, own) for p in img}
    bug = [i for i, (nm, room) in enumerate(own) if len(spec[i][0]) > room]
    e1 = sum(any(int(k[1:]) >= own[i][1] for k in O['plain'][i][6]) for i in bug)
    e2 = sum(fault(O['chk'][i], i, own[i][1]) for i in bug)
    e3 = sum(done(O[p][i], i) for p in img for i in range(len(P)) if i not in set(bug))
    k = P.index([92, 46])
    print('CB7 the room that 1.11.0 computes: too short for %d names; plain writes behind it on %d, chk ends in FAULT on %d; the others are right in both on %d of %d. `\\.`, room %d: plain %s %s, chk %s %s'
          % (len(bug), e1, e2, e3 // 2, len(P) - len(bug), own[k][1], O['plain'][k][0], sorted(O['plain'][k][6].items()), O['chk'][k][0], sorted(O['chk'][k][6].items())))
    env = {p: max(r[4] for r in R[p]) for p in img}
    stk = {p: max(r[5] for r in R[p]) for p in img}
    print('CB8 the most bytes of ENV and of STACK that a run changed: %s %s; the theorems ask for 368 and 32 for the arguments, and for 56' % (env, stk))
    print('    verdicts: %s' % {p: dict(collections.Counter(r[0] for r in R[p])) for p in img})
    # controls
    x1 = sum(fault(r, i, x[1]) for r, i, x, f in zip(R['plain'], at, X, fits) if not f)
    x2 = sum(r[0] == 'FAULT' and r[6] == written(i, x[1] - 1) for r, i, x, f in zip(R['chk'], at, X, fits) if not f and x[1] > 0)
    b0 = open(img['plain'], 'rb').read()
    at63 = [j for j in range(len(b0) - 9) if b0[j:j + 2] == b'\x48\xb8' and int.from_bytes(b0[j + 2:j + 10], 'little') == 63]
    L = [i for i, nm in enumerate(P) if len(nm) > 60]
    x3 = 0
    for n, j in enumerate(at63):
        m = bytearray(b0)
        m[j + 2] = 64
        q = os.path.join(work, 'mut%d.P.bin' % n)
        open(q, 'wb').write(m)
        Y = [(P[i], len(P[i]) + 3) for i in L]
        x3 += any(not done(r, i) for r, i in zip(call(work, q, 'mut%d' % n, Y), L))
    print('CBX1 plain judged as chk, where `out` does not fit: %d of %d; CBX2 the room one cell less than full: %d; CBX3 the label limit 63 as 64, at %d places in the code: a wrong answer at %d of them'
          % (x1, small, x2, len(at63), x3))
    ok = agree == len(P) and a == N and b == sum(fits) and c == small and over == small and len(bug) == 191 and e1 == e2 == len(bug) and e3 == 2 * (len(P) - len(bug))
    ok = ok and max(env.values()) <= 400 and max(stk.values()) <= 56 and x1 == 0 and x2 == 0 and x3 > 0
    print('S4-CARES-RUN-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    sys.exit(main(*sys.argv[1:]))
