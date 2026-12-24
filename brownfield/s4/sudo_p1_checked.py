#!/usr/bin/env python3
"""sudo_p1_checked.py: rows 1077, 1098 and 1099 (PREDICTIONS-SUDO-P1-CHECKED, OC5; PREDICTIONS-SUDO-BUFFER, SB6): the machine code of the ORIGINAL loop compiled WITH bounds checks (image/sudo-origchk), run on s4/'s inputs, against the two ends of `p1c_ran_full`.

usage: python3 -I -B s4/sudo_p1_checked.py WORK      (any cwd; WORK must not exist: the runner, the jobs)      a few seconds

The inputs, the runner and its records are sudo_test.py's; the text is `p1out` of tools/sudo_p1_domain.py, which SudoP1SpecCheck.lean holds against the Lean `p1Out`; `from` is the packed arguments with what lies behind them, and nothing more.
Covered: `size` at least 1 (`user_args` has `size` cells here, and the theorem wants one) and k not 0. End 1: a text for k arguments that is no longer than `size`. End 2, FAULT: every other covered input.
At both ends the cells of `from`, the 512 in front of `user_args` and those behind it must be as they were; the runner prints each cell that changed. At a FAULT `user_args` holds the bytes that the loop writes, from its start, and nothing behind them (row 1098; `p1c_ran` is silent on it). `p1pre` is written here after the Lean `p1Pre`.
Controls of that: one byte fewer, and the bytes moved by one cell, are the machine's on fewer inputs, for a written 0 does not show.
Row 1099: once more with `user_args` starting at 0x7700, a value that is no byte, by a copy of run_sudo.c that differs in that one number: each cell that was written shows, and both controls have to fail on every input.
Row 1100: on the caller's own calls (below) with the bug, how far `user_args` is the right text, at FAULT and at a return (`p1c_ran_args_full`); `user_args` starts at 0x7700. Its controls (row 1103) are two changed records of the same runs, a 1 in the place of the NUL, and another value in the cell in front of it: the judgement has to fail on each.
Control: the same inputs with the code that has no checks (image/sudo-orig).
The caller's own calls (row 1080): `size` is what the k arguments take with their NULs. On those: how often the right text comes back, a WRONG one with a normal return, and FAULT. The right text is `p2out` of tools/sudo_p2_domain.py, the fixed loop's.
LIMITS: Rosetta 2, not an x86-64 processor; `user_args` starts as zeros but in row 1099's line, so a written 0 does not show; a write of the value that was there does not show.
Exit 0 iff every line's claim holds.
"""
import importlib.util
import os
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)


def p1pre(k, l):
    """what the loop writes, in order, until it has its k arguments or would read behind l"""
    out, i = [], 0
    while k and i < len(l):
        b, last = l[i], i + 1 == len(l)
        if b == 0:
            out, i, k = out + [32], i + 1, k - 1
        elif b == 92 and last:
            break
        elif b == 92 and l[i + 1] not in (9, 10, 11, 12, 13, 32):
            out, i = out + [l[i + 1]], i + 2
        else:
            out, i = out + [b], i + 1
    return out


def main(work):
    s = importlib.util.spec_from_file_location('cov', os.path.join(here, 'sudo_p1_covered.py'))
    C = importlib.util.module_from_spec(s)
    s.loader.exec_module(C)
    dom, st = C.dom, C.st
    os.makedirs(work)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(here, 'run_sudo.c'), '-o', os.path.join(work, 'run_sudo')], check=True)
    X = list(st.inputs().values())
    text = [dom.p1out(k, list(m)) for _, k, m in X]
    fits = [S is not None and len(S) <= size for S, (size, _, _) in zip(text, X)]
    covered = [size > 0 and k > 0 for size, k, _ in X]
    one = [i for i in range(len(X)) if fits[i] and covered[i]]
    two = [i for i in range(len(X)) if not fits[i] and covered[i]]
    print('inputs %d: a text that fits on %d, none on %d; covered: the first end %d, the second %d; not covered (`size` 0) %d'
          % (len(X), sum(fits), len(X) - sum(fits), len(one), len(two), len(X) - sum(covered)))
    images = os.path.join(here, 'image')
    R = st.call(work, images, 'origchk', X)

    def around(i, r):
        return not r[3] and not st.outside(X[i], r[2])

    a = sum(R[i][0] == 'DONE' and R[i][1] == 1 and R[i][4] == ('2', '0') and R[i][2] == C.record(text[i]) and around(i, R[i]) for i in one)
    b = sum(R[i][0] == 'FAULT' and around(i, R[i]) for i in two)
    print('the first end: `user_args` returned with the theorem\'s text, nothing around it changed: %d of %d' % (a, len(one)))
    print('the second end: FAULT, nothing around `user_args` changed: %d of %d; on %d of them the loop had written in `user_args` before' % (b, len(two), sum(bool(R[i][2]) for i in two)))
    pre = {i: p1pre(X[i][1], list(X[i][2]))[:X[i][0]] for i in two}
    shown = lambda L: {j: c for j, c in enumerate(L) if c}
    c = sum(R[i][2] == shown(pre[i]) for i in two)
    full = sum(len(pre[i]) == X[i][0] for i in two)
    less, moved = (sum(R[i][2] == shown(f(pre[i])) for i in two) for f in (lambda L: L[:-1], lambda L: [0] + L[:-1]))
    print('row 1098, `user_args` at a FAULT holds what the loop writes from its start, and nothing behind it: %d of %d; full on %d of them; controls: one byte fewer %d, moved by one cell %d' % (c, len(two), full, less, moved))
    src, old = open(os.path.join(here, 'run_sudo.c'), encoding='utf-8').read(), 'u0[i] = j >= 0 && j < (int)size ? 0 : PAT;'
    assert src.count(old) == 1
    w2 = os.path.join(work, 'fill')
    os.makedirs(w2)
    with open(os.path.join(w2, 'run_sudo.c'), 'x', encoding='utf-8') as f:
        f.write(src.replace(old, old.replace('? 0 :', '? 0x7700 :')))
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(w2, 'run_sudo.c'), '-o', os.path.join(w2, 'run_sudo')], check=True)
    F = st.call(w2, images, 'origchk', X)
    seen = [sum(F[i][0] == 'FAULT' and not F[i][3] and F[i][2] == dict(enumerate(f(pre[i]))) for i in two) for f in (lambda L: L, lambda L: L[:-1], lambda L: [0] + L[:-1])]
    print('row 1099, the same with `user_args` starting at 0x7700, so that each written cell shows: %d of %d; controls: one byte fewer %d, moved by one cell %d' % (seen[0], len(two), *seen[1:]))
    s = importlib.util.spec_from_file_location('p2', os.path.join(os.path.dirname(here), 'tools', 'sudo_p2_domain.py'))
    P2 = importlib.util.module_from_spec(s)
    s.loader.exec_module(P2)

    def packed(k, m):
        i = 0
        for _ in range(k):
            i = m.index(0, i) + 1
        return i

    own = [i for i in range(len(X)) if covered[i] and X[i][0] == packed(X[i][1], X[i][2])]
    right = [i for i in own if fits[i] and text[i] == P2.p2out(X[i][1], list(X[i][2]))[0]]
    wrong = [i for i in own if fits[i] and i not in right]
    print('with the `size` that the caller computes: %d calls; the right text on %d, a wrong one and a normal return on %d (the machine\'s, %d), FAULT on %d'
          % (len(own), len(right), len(wrong), sum(R[i][0] == 'DONE' and R[i][2] == C.record(text[i]) for i in wrong), sum(R[i][0] == 'FAULT' for i in own)))
    hit = [i for i in own if st.has_bug(X[i])]
    good = {i: P2.p2out(X[i][1], list(X[i][2]))[0][:-1] + [0] for i in hit}
    first = {i: next((j for j, b in enumerate(good[i]) if F[i][2].get(j, 0x7700) != b), None) for i in hit}

    def trusted(i, c):
        j = next((j for j, b in enumerate(good[i]) if c.get(j, 0x7700) != b), None)
        return j is not None and good[i][j] == 92 and c.get(j) == 0

    front = [i for i in hit if first[i]]
    trust = [sum(trusted(i, F[i][2]) for i in hit), sum(trusted(i, {**F[i][2], first[i]: 1}) for i in hit), sum(trusted(i, {**F[i][2], first[i] - 1: good[i][first[i] - 1] ^ 1}) for i in front)]
    print('row 1100, of these the calls with the bug: %d, FAULT on %d; the first cell that is not the right text\'s holds a NUL where the right text has a backslash: %d; controls (row 1103): with a 1 there %d; with another value in front of it, on the %d that have a cell there, %d' % (len(hit), sum(F[i][0] == 'FAULT' for i in hit), *trust[:2], len(front), trust[2]))
    U = st.call(work, images, 'orig', X)
    out = sum(not around(i, U[i]) or U[i][0] not in ('DONE', 'FAULT', 'OVF', 'RES') for i in two)
    done = sum(U[i][0] == 'DONE' for i in two)
    print('control, the code without checks on those %d: a cell around `user_args` changed, or the process died, on %d; a normal return on %d; FAULT on %d' % (len(two), out, done, sum(U[i][0] == 'FAULT' for i in two)))
    held = len(one) == 562 and len(X) - sum(fits) == 441 and len(two) == 412 and a == len(one) and b == c == len(two) and seen == [len(two), 0, 0] and len(hit) == 300 and len(front) == 277 and trust == [300, 0, 0] and less < c and moved < c and out > 0
    print('SUDO-P1-CHECKED-END', 'ok' if held else 'NOT AS PREDICTED')
    return 0 if held else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
