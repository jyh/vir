#!/usr/bin/env python3
"""cares_short.py: row 1112 (PREDICTIONS-CARES-SHORT, SY7): the runs of the c-ares writer WITHOUT bounds checks held against what `wvu_ran` says, whether the bytes fit or not, and beside them the runs of the checked one (`wv_overflow_pair`).

usage: python3 -I -B s4/cares_short.py WORK      (any cwd; WORK must not exist: the runner, the jobs)      a few seconds

The names, the rooms, the runner, the specification and the reading of a line are cares_ran.py's; the code is image/cares-plain.P.bin, and image/cares-chk.P.bin for the pair. For every call with a room of one cell or more:
  without checks: a normal return, the answer is the number of the bytes, or 4294967295 where the name is refused, all of the bytes stand from the buffer's start on, behind its end too, and no other cell is changed;
  with checks, where the bytes do not fit: FAULT, and no cell at or behind the buffer's end is changed.
Controls: the same judgement of the unchecked runs with the bytes cut at the room has to fail on every call whose bytes do not fit; and with one byte more said to be written, on every call.
LIMITS: Rosetta 2, not an x86-64 processor; the names are up to 6 bytes over four values, and ten long ones; the cells around are the 512 in front of the buffer and those up to the end of its page. A test of what the theorem SAYS, against the bytes of the image, and no proof.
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
    os.makedirs(work)
    exe = os.path.join(work, 'run_cares')
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(here, 'run_cares.c'), '-o', exe], check=True)
    P = CN.names()
    E = [enc(n) for n in P]
    X = [(i, room) for i in range(len(P)) for room in range(1, len(E[i][0]) + 2)]
    J = [(P[i], room) for i, room in X]
    U = [read(l) for l in run(work, 'u', exe, 'cares-plain.P.bin', J)]
    C = [read(l) for l in run(work, 'c', exe, 'cares-chk.P.bin', J)]

    def says(r, i, o):
        """what `wvu_ran` says of a call, with the bytes o in the cells"""
        return r[0] == 'DONE' and r[1] == (len(E[i][0]) if E[i][1] else 4294967295) and r[2] == dict(enumerate(o)) and not r[3]

    long_ = [k for k, (i, room) in enumerate(X) if len(E[i][0]) > room]
    good = [says(U[k], i, E[i][0]) for k, (i, _) in enumerate(X)]
    behind = sum(len(E[X[k][0]][0]) - X[k][1] for k in long_)
    most = max(len(E[X[k][0]][0]) - X[k][1] for k in long_)
    print('SY7  without checks: %d of %d calls end as `wvu_ran` says; on %d of them the bytes do not fit (%d of these end so), and %d bytes stand behind the buffer, %d at most on one call' % (
        sum(good), len(X), len(long_), sum(good[k] for k in long_), behind, most))
    pair = sum(C[k][0] == 'FAULT' and all(0 <= c < X[k][1] for c in C[k][2]) and not C[k][3] for k in long_)
    print('     with checks: on %d of the %d the end is FAULT and no cell at or behind the buffer\'s end is changed' % (pair, len(long_)))
    cut = sum(says(U[k], X[k][0], E[X[k][0]][0][:X[k][1]]) for k in long_)
    more = sum(says(U[k], i, E[i][0] + [0]) for k, (i, _) in enumerate(X))
    print('     controls: with the bytes cut at the room %d of %d pass; with one byte more %d of %d' % (cut, len(long_), more, len(X)))
    ok = len(P) == 5471 and sum(good) == len(X) == 29820 and pair == len(long_) == 20244 and cut == more == 0
    print('CARES-SHORT-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
