#!/usr/bin/env python3
"""cares_own.py: row 1115 (PREDICTIONS-CARES-OWN, OW7): the runs of the c-ares writer in a buffer of the size that c-ares 1.11.0's own count gives for the name, held against what `wv_own_size` says.

usage: python3 -I -B s4/cares_own.py WORK      (any cwd; WORK must not exist: the runner, the jobs)      a few seconds

The names, the runner, the specification and the reading of a line are cares_short.py's; the room of each call is `cntL` of its name (tools/cares_rel_check.py: 1, then one for each byte, an escape pair as one, then one more unless the name is empty or its last byte is '.'). The code is image/cares-plain.P.bin, and image/cares-chk.P.bin beside it.
  a name ON the bug (`endsEscL`: the writer accepts it, no empty label and no label over 63 bytes, and the NAME ends on an escaped '.'; a refused name that ends so, as `.\\.`, is OFF the bug, and so is an accepted one with a closing dot behind the escaped one, as `a\\..`):
    without checks: a normal return, the answer is the room and one, all of the bytes stand from the buffer's start on, so ONE cell behind the buffer is written, with a 0, and no other cell is changed;
    with checks: FAULT, and no cell at or behind the buffer's end is changed.
  a name OFF the bug: both programs end alike, as `wvu_ran` says, and no cell at or behind the buffer's end is changed.
Controls, on the names on the bug: the judgement of the unchecked runs with the bytes cut at the room, and with a '.' in place of the last 0, has to fail on every call; on the names off the bug: with one byte more said to be written, on every call.
Controls of row 1122 (the non-author read of row 1115, M2: the three above reach the unchecked judgement only, and "cut" fails on the answer before it looks at a cell). Each has to fail on every call:
  K1  on the bug, the unchecked runs with the bytes cut at the room and the ANSWER NOT LOOKED AT: fails by the cell behind the buffer alone;
  K2  on the bug, the unchecked runs said to change no cell at or behind the buffer's end (the clause of the checked judgement, held against the program that does write there);
  K3  on the bug, the checked runs said to end with a normal return;
  K4  off the bug, the checked runs with one byte more said to be written.
  (Row 1122's read, M2: once the first two lines are full, K1, K3 and K4 are 0 by logic; only K2 uses a judgement that those lines do not.)
Controls on the DATA (row 1123): the judgements of the first two lines, held against each run with one thing changed in it: the cell behind the buffer not written, or a second one written; FAULT rewritten as a normal return; a cell written at the buffer's end, or in front of it; a cell of the name changed. Each has to accept 0. Row 1130 (the non-author read of row 1123, M1: no control changed a verdict or an answer of the unchecked runs or of a run off the bug): four more, the unchecked run on the bug rewritten as FAULT, its answer one less (the room), a run off the bug rewritten as FAULT, its answer one more; and a fifth, the first cell of the buffer holding another value, for "the cells are the bytes", which every other changed cell reaches only together with a clause on the cells at or behind the room.Covered only TOGETHER with another clause, so that no control shows one of them alone: on the bug the answer (asked twice, as the bytes' number and as the room and one, which are equal there) and the two clauses on the cell behind the buffer (they follow from the cells being the bytes); off the bug "no cell at or behind the end" (it follows the same way). They show that a judgement REJECTS a run that differs so; they are a test of this script's judgements, and no second measurement of the image.
LIMITS: Rosetta 2, not an x86-64 processor; the names are up to 6 bytes over four values, and ten long ones; the cells around are the 512 in front of the buffer and those up to the end of its page; the room is the count of the Lean specification, transcribed, and not a run of the library's counting loop. A test of what the theorem SAYS, against the bytes of the image.
Exit 0 iff every line's claim holds.
"""
import os
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
tools = os.path.join(os.path.dirname(here), 'tools')


def main(work):
    sys.path[:0] = [here, tools]
    sys.argv = [sys.argv[0], tools]                       # cares_enc_check.py reads the folder of the tools from there
    import cares_native as CN
    from cares_name_behind import run
    from cares_ran import enc, read
    from cares_rel_check import endsEscL, cntL
    os.makedirs(work)
    exe = os.path.join(work, 'run_cares')
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(here, 'run_cares.c'), '-o', exe], check=True)
    P = CN.names()
    E = [enc(n) for n in P]
    room = [cntL(n) for n in P]
    J = list(zip(P, room))
    U = [read(l) for l in run(work, 'u', exe, 'cares-plain.P.bin', J)]
    C = [read(l) for l in run(work, 'c', exe, 'cares-chk.P.bin', J)]
    on = [i for i, n in enumerate(P) if endsEscL(n)]
    off = [i for i, n in enumerate(P) if not endsEscL(n)]

    def says(r, i, o):
        """what `wvu_ran` says of a call, with the bytes o in the cells"""
        return r[0] == 'DONE' and r[1] == (len(o) if E[i][1] else 4294967295) and r[2] == dict(enumerate(o)) and not r[3]

    def inside(r, i):
        return all(0 <= c < room[i] for c in r[2])

    u_on = sum(says(U[i], i, E[i][0]) and U[i][1] == room[i] + 1 and [c for c in sorted(U[i][2]) if c >= room[i]] == [room[i]] and U[i][2][room[i]] == 0 for i in on)
    c_on = sum(C[i][0] == 'FAULT' and inside(C[i], i) and not C[i][3] for i in on)
    print('OW7  on the bug, %d names, each in a buffer of its own count: without checks %d end with a normal return, the answer one more than the room, and exactly one cell behind the buffer written, with a 0; with checks %d end in FAULT with no cell at or behind the buffer\'s end changed' % (len(on), u_on, c_on))
    u_off = sum(says(U[i], i, E[i][0]) and inside(U[i], i) for i in off)
    c_off = sum(says(C[i], i, E[i][0]) and inside(C[i], i) for i in off)
    print('     off the bug, %d names: without checks %d end as `wvu_ran` says with no cell at or behind the buffer\'s end changed; with checks %d' % (len(off), u_off, c_off))
    cut = sum(says(U[i], i, E[i][0][:room[i]]) for i in on)
    dot = sum(says(U[i], i, E[i][0][:-1] + [46]) for i in on)
    more = sum(says(U[i], i, E[i][0] + [0]) for i in off)
    print('     controls: on the bug, with the bytes cut at the room %d of %d pass, with a dot for the last 0 %d; off the bug, with one byte more %d of %d' % (cut, len(on), dot, more, len(off)))
    k1 = sum(U[i][0] == 'DONE' and U[i][2] == dict(enumerate(E[i][0][:room[i]])) and not U[i][3] for i in on)
    k2 = sum(inside(U[i], i) for i in on)
    k3 = sum(C[i][0] == 'DONE' and inside(C[i], i) and not C[i][3] for i in on)
    k4 = sum(says(C[i], i, E[i][0] + [0]) for i in off)
    print('     controls of row 1122: on the bug, cut at the room with the answer not looked at %d of %d pass, the unchecked runs said to change no cell at or behind the end %d, the checked runs said to return normally %d; off the bug, the checked runs with one byte more %d of %d' % (k1, len(on), k2, k3, k4, len(off)))
    # Controls on the DATA (row 1123; the non-author read of row 1122, M1 and M2): the judgements of the first two lines as functions, held against
    # each run with ONE thing changed in it. Each has to accept 0; unchanged, they give the first two lines' counts again (the assert).
    def j_uon(r, i):
        return says(r, i, E[i][0]) and r[1] == room[i] + 1 and [c for c in sorted(r[2]) if c >= room[i]] == [room[i]] and r[2][room[i]] == 0

    def j_con(r, i):
        return r[0] == 'FAULT' and inside(r, i) and not r[3]

    def j_off(r, i):
        return says(r, i, E[i][0]) and inside(r, i)

    assert (sum(j_uon(U[i], i) for i in on), sum(j_con(C[i], i) for i in on), sum(j_off(U[i], i) for i in off), sum(j_off(C[i], i) for i in off)) == (u_on, c_on, u_off, c_off)

    def cell(r, c, x):
        """the run r with cell c of the buffer changed to x (None: not changed at all)"""
        d = dict(r[2])
        d.pop(c, None)
        if x is not None:
            d[c] = x
        return (r[0], r[1], d, r[3])

    def name_hit(r):
        return (r[0], r[1], r[2], True)

    def fault(r):
        return ('FAULT',) + tuple(r[1:])

    def answer(r, d):
        return (r[0], r[1] + d, r[2], r[3])

    def inner(r):
        """the first cell of the buffer, which is inside the room of every call (the room is 1 at least), holding another value"""
        return cell(r, 0, 1 if r[2].get(0) != 1 else 2)

    D = [('on the bug, without checks, the cell behind the buffer not written', sum(j_uon(cell(U[i], room[i], None), i) for i in on), len(on)),
         ('the same, a second cell behind it written', sum(j_uon(cell(U[i], room[i] + 1, 0), i) for i in on), len(on)),
         ('on the bug, with checks, FAULT rewritten as a normal return', sum(j_con(('DONE',) + tuple(C[i][1:]), i) for i in on), len(on)),
         ('the same, a cell written at the buffer\'s end', sum(j_con(cell(C[i], room[i], 0), i) for i in on), len(on)),
         ('the same, a cell written in front of the buffer', sum(j_con(cell(C[i], -1, 0), i) for i in on), len(on)),
         ('off the bug, without checks, a cell written at the buffer\'s end', sum(j_off(cell(U[i], room[i], 0), i) for i in off), len(off)),
         ('off the bug, with checks, the same', sum(j_off(cell(C[i], room[i], 0), i) for i in off), len(off)),
         ('a cell of the name changed, all four judgements', sum(j_uon(name_hit(U[i]), i) + j_con(name_hit(C[i]), i) for i in on) + sum(j_off(name_hit(U[i]), i) + j_off(name_hit(C[i]), i) for i in off), 2 * len(P)),
         # row 1130 (the read of row 1123, M1): the verdict and the answer, which no control above changes
         ('on the bug, without checks, the return rewritten as FAULT', sum(j_uon(fault(U[i]), i) for i in on), len(on)),
         ('the same, the answer one less, the room', sum(j_uon(answer(U[i], -1), i) for i in on), len(on)),
         ('off the bug, the return rewritten as FAULT, both programs', sum(j_off(fault(U[i]), i) + j_off(fault(C[i]), i) for i in off), 2 * len(off)),
         ('off the bug, the answer one more, both programs', sum(j_off(answer(U[i], 1), i) + j_off(answer(C[i], 1), i) for i in off), 2 * len(off)),
         # the same row, found by its author while the page was written: "the cells are the bytes" had no control of its own, every changed cell above lies at or behind the room
         ('the first cell of the buffer changed, the unchecked runs on the bug and both programs off it', sum(j_uon(inner(U[i]), i) for i in on) + sum(j_off(inner(U[i]), i) + j_off(inner(C[i]), i) for i in off), len(on) + 2 * len(off))]
    print('     controls on the data (row 1123), each run with one thing changed, accepted: ' + '; '.join('%s %d of %d' % d for d in D))
    ok = len(P) == 5471 and u_on == c_on == len(on) == 191 and u_off == c_off == len(off) == 5280 and cut == dot == more == 0 and k1 == k2 == k3 == k4 == 0 and all(d[1] == 0 for d in D)
    print('CARES-OWN-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
