#!/usr/bin/env python3
"""sudo_short.py: row 1113 (PREDICTIONS-SUDO-SHORT): the runs of sudo's packed loop WITHOUT bounds checks (image/sudo-orig) held against what `p1u_ran` says, whether the text fits `user_args` or not, and beside them the runs of the checked one (image/sudo-origchk, `p1_overflow_pair`).

usage: python3 -I -B s4/sudo_short.py --count    (any cwd; no machine runs: the inputs, the texts and how many do not fit)      a second
       python3 -I -B s4/sudo_short.py WORK       (any cwd; WORK must not exist: the runner, the jobs)                         a few seconds

The inputs and the reading of a line are sudo_test.py's; the text S is `p1out` of tools/sudo_p1_domain.py, which SudoP1SpecCheck.lean holds against the Lean `p1Out`. The runner is a copy of run_sudo.c that differs in one number: `user_args` starts at 0x7700 in every cell, a value that is no byte, and the cells around it hold the pattern, so every cell that is written shows, a written 0 too.
Covered (the premises of both theorems): `size` at least 1, k not 0, and one pass over `from` has a text S for k arguments. For every covered call:
  without checks: a normal return with the answer 1, 0; S with its last byte made a NUL stands in the cells from the buffer's start on, behind its end too where S is longer than `size`; no other cell of the 512 in front, of the cells behind up to the end of the page, or of `from` is changed;
  with checks, where S is longer than `size`: FAULT, no cell at or behind the buffer's end is changed, and none in front or in `from`.
Controls: the judgement of the unchecked runs has to fail (a) with S cut at `size`, on every call whose text does not fit; (b) with one cell more said to be written, on every call; (c) with the last byte left as it is in S, on every call. And two for the judgement of the checked runs, each on every call whose text does not fit: (d) the checked run said to return normally; (e) the clause "no cell at or behind the buffer's end is changed" held against the UNCHECKED run, which does write there. Once the two first lines are full, (a) to (e) are 0 by logic; they read the judgement's text. Controls on the DATA (row 1123): both judgements held against each run with one thing changed in it (the first cell behind the buffer not written; one cell more; the verdict rewritten; a cell written at the buffer's end or in front of it; a cell in front of `from`, or of `from`, changed): each has to accept 0. Row 1130 (the non-author read of row 1123, M1: no control changed the answer): two more, the answer 0 for 1, and the second answer word 1 for 0. They show that a judgement REJECTS a run that differs so, and are no second measurement of the images.
The closed call of SudoShort.lean (`cpuT`): `\\` NUL `a` NUL, one argument, `size` 2. It is run beside the inputs and is not counted with them.
The closed call of SudoOwnFit.lean (`cpuF`, row 1129; run here since row 1130): `\\` NUL NUL NUL, one argument, `size` 2, a hit whose text fits. `p1_own_fit_pair`: BOTH images return normally with the answer 1, NUL and NUL in the buffer's two cells, and no other cell changed. Its two runs are held against the unchecked judgement, and each with the cell behind the buffer written, and each rewritten as FAULT, has to be refused. Not counted with the inputs either.
LIMITS: Rosetta 2, not an x86-64 processor; the inputs are sudo_test.py's 1,003, texts of at most some tens of bytes; the cells around are the 512 in front of the buffer and those up to the end of its page; a write of the value that was there does not show; `--count` runs no machine code. A test of what the theorems SAY, against the bytes of the two images: it does not check a proof.
Exit 0 iff every line's claim holds (`--count`: always 0, it predicts nothing).
"""
import importlib.util
import os
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)

CLOSED = (2, 1, b'\\\0a\0')
FIT = (2, 1, b'\\\0\0\0')      # row 1129: SudoOwnFit.lean's `cpuF`


def population():
    s = importlib.util.spec_from_file_location('cov', os.path.join(here, 'sudo_p1_covered.py'))
    C = importlib.util.module_from_spec(s)
    s.loader.exec_module(C)
    X = list(C.st.inputs().values())
    text = [C.dom.p1out(k, list(m)) for _, k, m in X]
    cov = [i for i, (size, k, _) in enumerate(X) if size > 0 and k > 0 and text[i] is not None]
    long_ = [i for i in cov if len(text[i]) > X[i][0]]
    return C, X, text, cov, long_


def counts(C, X, text, cov, long_):
    st = C.st
    own = [i for i in long_ if st.callers_size(X[i])]
    print('inputs %d: `size` 0 on %d, no text on %d (of them %d with `size` 0); covered %d: the text fits on %d and does not on %d'
          % (len(X), sum(x[0] == 0 for x in X), sum(S is None for S in text), sum(S is None and x[0] == 0 for S, x in zip(text, X)), len(cov), len(cov) - len(long_), len(long_)))
    print('of the %d: %d bytes of the texts lie behind `size`, %d at most on one call; %d are calls with the `size` that the caller computes, each of them with the bug: %s'
          % (len(long_), sum(len(text[i]) - X[i][0] for i in long_), max(len(text[i]) - X[i][0] for i in long_), len(own), all(st.has_bug(X[i]) for i in own)))
    print('the last byte of a text is a blank (32) on %d of the %d covered; the longest text has %d bytes' % (sum(text[i][-1] == 32 for i in cov), len(cov), max(len(text[i]) for i in cov)))
    return own


def main(work):
    C, X, text, cov, long_ = population()
    st = C.st
    own = counts(C, X, text, cov, long_)
    src, old = open(os.path.join(here, 'run_sudo.c'), encoding='utf-8').read(), 'u0[i] = j >= 0 && j < (int)size ? 0 : PAT;'
    assert src.count(old) == 1
    os.makedirs(work)
    with open(os.path.join(work, 'run_sudo.c'), 'x', encoding='utf-8') as f:
        f.write(src.replace(old, old.replace('? 0 :', '? 0x7700 :')))
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(work, 'run_sudo.c'), '-o', os.path.join(work, 'run_sudo')], check=True)
    images = os.path.join(here, 'image')
    J = X + [CLOSED, FIT]
    U = st.call(work, images, 'orig', J)
    K = st.call(work, images, 'origchk', J)
    uf, kf = U.pop(), K.pop()
    ut, kt = U.pop(), K.pop()

    def says(r, cells):
        """what `p1u_ran` says of a call, with the list `cells` written from the buffer's start"""
        return r[0] == 'DONE' and r[1] == 1 and r[4] == ('2', '0') and r[2] == dict(enumerate(cells)) and not r[3]

    def held(r, size):
        """the second half of `p1_overflow_pair`, and nothing in front or in `from`"""
        return r[0] == 'FAULT' and all(0 <= c < size for c in r[2]) and not r[3]

    nul = {i: text[i][:-1] + [0] for i in cov}
    good = {i: says(U[i], nul[i]) for i in cov}
    print('SS7  without checks: %d of %d covered calls end as `p1u_ran` says; on %d of them the text does not fit (%d of these end so)' % (sum(good.values()), len(cov), len(long_), sum(good[i] for i in long_)))
    pair = sum(held(K[i], X[i][0]) for i in long_)
    print('     with checks: on %d of the %d the end is FAULT and no cell at or behind the buffer\'s end is changed; of the %d with the caller\'s `size`: %d without checks, %d with' % (
        pair, len(long_), len(own), sum(good[i] for i in own), sum(held(K[i], X[i][0]) for i in own)))
    cut = sum(says(U[i], nul[i][:X[i][0]]) for i in long_)
    more = sum(says(U[i], nul[i] + [0]) for i in cov)
    blank = sum(says(U[i], text[i]) for i in cov)
    print('     controls: with the text cut at `size` %d of %d pass; with one cell more %d of %d; with the last byte not made a NUL %d of %d' % (cut, len(long_), more, len(cov), blank, len(cov)))
    kok = sum(K[i][0] == 'DONE' for i in long_)
    ukept = sum(all(0 <= c < X[i][0] for c in U[i][2]) for i in long_)
    print('     controls of the checked judgement: the checked runs said to return normally %d of %d; the unchecked runs said to change no cell at or behind the buffer\'s end %d of %d' % (kok, len(long_), ukept, len(long_)))
    # Controls on the DATA (row 1123): the two judgements held against each run with ONE thing changed in it. Each has to accept 0.
    def cell(r, c, x):
        """the run r with cell c of the buffer changed to x (None: not changed at all)"""
        d = dict(r[2])
        d.pop(c, None)
        if x is not None:
            d[c] = x
        return r[:2] + (d,) + r[3:]

    def other(r):
        return r[:3] + (True,) + r[4:]

    D = [('without checks, the first cell behind the buffer not written', sum(says(cell(U[i], X[i][0], None), nul[i]) for i in long_), len(long_)),
         ('without checks, one cell more behind the text written', sum(says(cell(U[i], len(nul[i]), 0), nul[i]) for i in cov), len(cov)),
         ('without checks, the return rewritten as FAULT', sum(says(('FAULT',) + U[i][1:], nul[i]) for i in cov), len(cov)),
         ('with checks, FAULT rewritten as a normal return', sum(held(('DONE',) + K[i][1:], X[i][0]) for i in long_), len(long_)),
         ('with checks, a cell written at the buffer\'s end', sum(held(cell(K[i], X[i][0], 0), X[i][0]) for i in long_), len(long_)),
         ('with checks, a cell written in front of the buffer', sum(held(cell(K[i], -1, 0), X[i][0]) for i in long_), len(long_)),
         ('a cell in front of `from`, or of `from`, changed, both judgements', sum(says(other(U[i]), nul[i]) for i in cov) + sum(held(other(K[i]), X[i][0]) for i in long_), len(cov) + len(long_)),
         # row 1130 (the read of row 1123, M1): the answer and the answer words, which no control above changes
         ('without checks, the answer 0 for 1', sum(says(U[i][:1] + (0,) + U[i][2:], nul[i]) for i in cov), len(cov)),
         ('without checks, the second answer word 1 for 0', sum(says(U[i][:4] + (('2', '1'),), nul[i]) for i in cov), len(cov))]
    print('     controls on the data (row 1123), each run with one thing changed, accepted: ' + '; '.join('%s %d of %d' % d for d in D))
    closed = says(ut, [0, 97, 0]) and held(kt, 2) and C.dom.p1out(1, list(CLOSED[2])) == [0, 97, 32]
    print('     the closed call: without checks NUL, `a` in the buffer and a NUL behind it, a normal return; with checks FAULT and the cell behind as it was: %s' % closed)
    fit = says(uf, [0, 0]) and says(kf, [0, 0]) and C.dom.p1out(1, list(FIT[2])) == [0, 32] and st.callers_size(FIT) and st.has_bug(FIT)
    unfit = sum(says(cell(r, 2, 0), [0, 0]) + says(('FAULT',) + r[1:], [0, 0]) for r in (uf, kf))
    print('     the closed call of row 1129, a hit that fits: without checks AND with checks a normal return, NUL and NUL in the buffer, no other cell changed: %s; its two runs with the cell behind written, and rewritten as FAULT, accepted: %d of 4' % (fit, unfit))
    ok = PREDICTED == (len(X), len(cov), len(long_), len(own)) and sum(good.values()) == len(cov) and pair == len(long_) and cut == more == blank == 0 and kok == ukept == 0 and all(d[1] == 0 for d in D) and closed and fit and unfit == 0
    print('SUDO-SHORT-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


PREDICTED = (1003, 858, 296, 153)      # (inputs, covered, the text does not fit, of them with the caller's `size`): `--count`'s numbers, written before the pin and before the first run of a machine


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    if sys.argv[1] == '--count':
        counts(*population())
        sys.exit(0)
    sys.exit(main(sys.argv[1]))
