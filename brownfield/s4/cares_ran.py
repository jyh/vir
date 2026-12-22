#!/usr/bin/env python3
"""cares_ran.py: rows 1087, 1085 and 1095 (PREDICTIONS-CARES-RAN, CR5): the runs of the checked c-ares writer held against the two cases of `wvc_ran_full`.

usage: python3 -I -B s4/cares_ran.py WORK      (any cwd; WORK must not exist: the runner, the jobs)      a few seconds

The names and the rooms are cares_test.py's, the runner is run_cares.c and the code image/cares-chk.P.bin. Written here and not taken from cares_test.py: the specification (`lab`, `encW`, `enc`, after the Lean text; compared with the Python copy in tools/), and what the theorem says of a call:
  the bytes fit: status 0, the answer is their number, or 4294967295 where the name is refused, the buffer holds them from its start and is otherwise as it was, and so are the name and the cells around;
  they do not: status FAULT, the buffer is full with the first of the bytes, and the name and the cells around the buffer are as they were. (`wvc_ran`, row 1087, is silent on the name and the buffer there, `wvc_ran_name`, row 1085, on the buffer.)
A room of no cell is outside of the theorem and is only counted.
Controls: the same judgement with the case split moved by one cell has to fail on every case at the border; and of the buffer at a FAULT (row 1097), said to have been filled up to one cell before its end, or one cell further, no call may pass.
LIMITS: Rosetta 2, not an x86-64 processor; the names are up to 6 bytes over four values, and ten long ones; the cells around are the 512 in front of the buffer and those up to the end of its page.
Exit 0 iff every line's claim holds.
"""
import os
import struct
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
tools = os.path.join(os.path.dirname(here), 'tools')
SHARDS = 4


def lab(s):
    if not s:
        return [], []
    if len(s) == 1:
        return ([], s) if s[0] == 46 else (s, [])
    if s[0] == 46:
        return [], s
    if s[0] == 92:
        a, r = lab(s[2:])
        return [s[1]] + a, r
    a, r = lab(s[1:])
    return [s[0]] + a, r


def encW(s):
    if not s:
        return [0], True
    a, r = lab(s)
    if s[0] == 46 or len(a) > 63:
        return [], False
    o, ok = encW(r[1:])
    return [len(a)] + a + o, ok


def enc(s):
    return encW([] if s == [46] else s)


def run(work, X):
    def shard(k):
        p = os.path.join(work, 'jobs%d.bin' % k)
        with open(p, 'wb') as f:
            for nm, room in X[k::SHARDS]:
                f.write(struct.pack('<QQ', room, len(nm) + 1) + bytes(nm) + b'\0')
        r = subprocess.run([os.path.join(work, 'run_cares'), os.path.join(here, 'image', 'cares-chk.P.bin'), p], capture_output=True, text=True, check=True)
        return r.stdout.splitlines()
    out = [None] * len(X)
    with ThreadPoolExecutor(SHARDS) as e:
        for k, L in enumerate(e.map(shard, range(SHARDS))):
            assert len(L) == len(X[k::SHARDS]), (k, len(L))
            out[k::SHARDS] = L
    return out


def read(line):
    """(verdict, answer, {the buffer's changed cells}, were the name's cells changed)"""
    v, _, a, _, _, _, ch = line.split('\t')
    U, name = {}, False
    for c in [] if ch == '-' else ch.split(','):
        at, x = c.split(':')
        if at[0] == 'u':
            U[int(at[1:])] = int(x)
        else:
            name = True
    return v, int(a), U, name


def says(r, o, ok, room, fits):
    """what the theorem says of this call, in the case `fits`"""
    v, a, U, name = r
    around = all(0 <= i < room for i in U)
    if fits:
        return v == 'DONE' and a == (len(o) if ok else 4294967295) and U == dict(enumerate(o)) and not name and around
    return v == 'FAULT' and U == dict(enumerate(o[:room])) and not name


def main(work):
    sys.path.insert(0, tools)
    sys.argv = [sys.argv[0], tools]                       # cares_enc_check.py reads the folder of the tools from there
    import cares_native as CN
    from cares_enc_check import enc as enc0
    os.makedirs(work)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(here, 'run_cares.c'), '-o', os.path.join(work, 'run_cares')], check=True)
    P = CN.names()
    E = [enc(n) for n in P]
    same = sum(e[0] == list(enc0(n)[0]) and e[1] == bool(enc0(n)[1]) for e, n in zip(E, P))
    print('the specification, written again from the Lean text, as in tools/: %d of %d names' % (same, len(P)))
    X, at = [], []
    for i, n in enumerate(P):
        for room in range(len(E[i][0]) + 2):
            X.append((n, room))
            at.append(i)
    R = [read(l) for l in run(work, X)]
    zero = sum(room == 0 for _, room in X)
    C = [j for j in range(len(X)) if X[j][1] > 0]
    fit = [j for j in C if len(E[at[j]][0]) <= X[j][1]]
    fits = set(fit)
    not_ = [j for j in C if j not in fits]
    a = sum(says(R[j], *E[at[j]], X[j][1], True) for j in fit)
    b = sum(says(R[j], *E[at[j]], X[j][1], False) for j in not_)
    print('cases %d, %d with no cell; the theorem covers %d: the bytes fit in %d, they do not in %d' % (len(X), zero, len(C), len(fit), len(not_)))
    print('the first end is as the theorem says on %d of %d, the second on %d of %d' % (a, len(fit), b, len(not_)))
    print('in the second end: at a FAULT the name was untouched on %d, and the buffer full with the first bytes on %d' % (sum(not R[j][3] for j in not_), sum(R[j][2] == dict(enumerate(E[at[j]][0][:X[j][1]])) for j in not_)))
    lo = [j for j in fit if len(E[at[j]][0]) == X[j][1]]
    hi = [j for j in not_ if len(E[at[j]][0]) == X[j][1] + 1]
    c1 = sum(says(R[j], *E[at[j]], X[j][1], False) for j in lo)
    c2 = sum(says(R[j], *E[at[j]], X[j][1], True) for j in hi)
    print('control: the split one cell lower: %d of the %d calls with an exact fit pass; one cell higher: %d of the %d that miss one cell' % (c1, len(lo), c2, len(hi)))
    c3 = [sum(R[j][2] == dict(enumerate(E[at[j]][0][:X[j][1] + k])) for j in not_) for k in (-1, 1)]
    print('control, row 1097: at a FAULT the buffer full but for its last cell: %d of %d; and one cell further: %d' % (c3[0], len(not_), c3[1]))
    ok = c3 == [0, 0] and same == len(P) == 5471 and a == len(fit) and b == len(not_) and (len(X), len(C), len(fit), len(not_)) == (35291, 29820, 9576, 20244) and c1 == c2 == 0 and lo and hi
    print('CARES-RAN-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
