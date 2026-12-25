#!/usr/bin/env python3
"""cares_name_behind.py: row 1091 (PREDICTIONS-CARES-NAME, addendum 1): what the two c-ares writers, unchecked and checked, do to the NAME: at the addresses of run_cares.c, and with the name right behind the buffer.

usage: python3 -I -B s4/cares_name_behind.py WORK      (any cwd; WORK must not exist: two runners, the jobs)      about half a minute

Why: at the addresses of run_cares.c, which are those of `wvc_ran_name`, the name lies in front of the buffer, so an overflow of the buffer does not come near it. The place where it would is the cell behind the buffer, and `wvc_fault_name` leaves that place out by its premise `hap` (row 1094: `wvc_fault_any` does not).
  NM8   run_cares.c as it is, the unchecked program: is the name as it was?
  NM9   the name right behind the buffer, the checked program: the end that `wvc_ran_name` states for its own addresses, with the name in it
  NM10  the name right behind the buffer, the unchecked program, in the room that 1.11.0 computes
The second runner is run_cares.c with two places changed by this script, each found exactly once: the name's address, and what the cells behind the buffer hold before a call. There a changed cell u<i> with i at or above the room, and below room + n, is the name's.
The control is NM10: the name's cells are looked at in the same way there, and have to be seen changed. A second one (row 1096) is of NM9's own calls: the runner itself changes the name's first cell behind each call, or its NUL, and has to be seen to.
LIMITS: Rosetta 2, not an x86-64 processor; the names are up to 6 bytes over four values, and ten long ones. A test and no proof. The theorem for NM9's calls is `wvc_ran_behind` (row 1102, Brownfield/S2B/RanBehind.lean); for NM10's, those of the unchecked program, there is one for a single call, `\\.`: `wvu_closed_behind` (row 1104, Brownfield/S2B/CaresHarm.lean). A room of no cell is left out.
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
CHANGES = (('W(ENV0) = ARGS;', 'W(ENV0) = USER + 8 * room;'),
           ('u0[i] = PAT; }', 'u0[i] = j >= (int)*room && j < (int)(*room + *n) ? job[k][16 + j - (int)*room] : PAT; }'))


HOOK = 'call(); alarm(0);'                             # row 1096: behind it the runner changes one cell of the name, whose address and length stand at ENV0
PLANTS = (('first cell', 'W(W(ENV0)) ^= 1;'), ('NUL', 'W(W(ENV0) + 8 * (W(ENV0 + 8) - 1)) ^= 1;'))


def runner(work, name, text):
    c, out = os.path.join(work, name + '.c'), os.path.join(work, name)
    with open(c, 'x') as f:
        f.write(text)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', c, '-o', out], check=True)
    return out


def run(work, tag, exe, image, X):
    def shard(k):
        p = os.path.join(work, '%s%d.bin' % (tag, k))
        with open(p, 'xb') as f:
            for nm, room in X[k::SHARDS]:
                f.write(struct.pack('<QQ', room, len(nm) + 1) + bytes(nm) + b'\0')
        return subprocess.run([exe, os.path.join(here, 'image', image), p], capture_output=True, text=True, check=True).stdout.splitlines()
    out = [None] * len(X)
    with ThreadPoolExecutor(SHARDS) as e:
        for k, L in enumerate(e.map(shard, range(SHARDS))):
            assert len(L) == len(X[k::SHARDS]), (k, len(L))
            out[k::SHARDS] = L
    return out


def main(work):
    sys.path[:0] = [here, tools]
    sys.argv = [sys.argv[0], tools]                       # cares_enc_check.py reads the folder of the tools from there
    import cares_native as CN
    from cares_ran import enc, read
    os.makedirs(work)
    src = open(os.path.join(here, 'run_cares.c')).read()
    behind = src
    for a, b in CHANGES:
        assert behind.count(a) == 1, a
        behind = behind.replace(a, b)
    front, back = runner(work, 'front', src), runner(work, 'behind', behind)
    P = CN.names()
    E = [enc(n) for n in P]
    X = [(i, room) for i in range(len(P)) for room in range(1, len(E[i][0]) + 2)]
    J = [(P[i], room) for i, room in X]
    own = [(i, CN.count_p1(n)) for i, n in enumerate(P)]
    ok = len(X) == 29820

    # NM8: the name lies in front of the buffer, the program is the unchecked one
    A = [read(l) for l in run(work, 'a', front, 'cares-plain.P.bin', J)]
    kept = sum(r[0] == 'DONE' and not r[3] for r in A)
    over = sum(any(i >= room for i in r[2]) for r, (_, room) in zip(A, X))
    print('NM8  unchecked, the name in front of the buffer: %d of %d calls leave the name as it was; %d of them write behind the buffer' % (kept, len(X), over))
    ok &= kept == len(X)

    # NM9: the name right behind the buffer, the program is the checked one
    B = [read(l) for l in run(work, 'b', back, 'cares-chk.P.bin', J)]
    good, bad, full = [0, 0], 0, 0
    for (v, a, U, other), (i, room) in zip(B, X):
        o, fine = E[i]
        fits = len(o) <= room
        if fits:
            right = v == 'DONE' and a == (len(o) if fine else 4294967295) and U == dict(enumerate(o))
        else:
            right = v == 'FAULT' and all(0 <= c < room for c in U)
            full += right and U == dict(enumerate(o[:room]))
        good[not fits] += right and not other
        bad += any(room <= c < room + len(P[i]) + 1 for c in U)
    print('NM9  checked, the name right behind the buffer: %d calls end as they should where the bytes fit, %d where they do not; the name is changed on %d' % (good[0], good[1], bad))
    ok &= good == [9576, 20244] and bad == 0
    print('     row 1096: at the FAULT the buffer is full with the first of the bytes on %d' % full)
    ok &= full == 20244
    assert behind.count(HOOK) == 1
    for k, (what, plant) in enumerate(PLANTS):
        exe = runner(work, 'plant%d' % k, behind.replace(HOOK, HOOK + ' ' + plant))
        D = [read(l) for l in run(work, 'p%d' % k, exe, 'cares-chk.P.bin', J)]
        seen = sum(any(room <= c < room + len(P[i]) + 1 for c in r[2]) for r, (i, room) in zip(D, X))
        print('     row 1096, control: the runner changes the name\'s %s behind the call: seen on %d' % (what, seen))
        ok &= seen == len(X)

    # NM10: the same place, the unchecked program, 1.11.0's own room
    C = [read(l) for l in run(work, 'c', back, 'cares-plain.P.bin', [(P[i], room) for i, room in own])]
    short, lost, right = 0, 0, 0
    for (v, a, U, other), (i, room) in zip(C, own):
        o, fine = E[i]
        said = v == 'DONE' and a == (len(o) if fine else 4294967295) and U == dict(enumerate(o)) and not other
        if len(o) > room:
            short += 1
            lost += said and len(o) == room + 1 and P[i][0] != 0 and U.get(room) == 0
        else:
            right += said
    print('NM10 unchecked, the name right behind the buffer, in the room that 1.11.0 computes: too short on %d names, and on %d of these the first byte of the name is a 0 afterwards; the other %d calls are right' % (short, lost, right))
    ok &= (short, lost, right) == (191, 191, 5280)
    print('CARES-NAME-BEHIND-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
