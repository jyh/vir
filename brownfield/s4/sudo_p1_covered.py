#!/usr/bin/env python3
"""sudo_p1_covered.py: row 1068 (PREDICTIONS-SUDO-P1-EXACT-UP, XU6): the machine code of the ORIGINAL loop (image/sudo-orig, the plain term's), run on the inputs that `p1_x86_any_out_reaches` covers, against the text that the theorem gives.

usage: python3 -I -B s4/sudo_p1_covered.py WORK      (any cwd; WORK must not exist: the runner, the jobs)      under a minute

The inputs, the runner and the C's copy are sudo_test.py's; the text is `p1out` of tools/sudo_p1_domain.py, which SudoP1SpecCheck.lean holds against the Lean `p1Out`. `from` is the packed arguments with what lies behind them, and nothing more.
Covered: a text for k arguments, no longer than `size`. The run's record is every cell that changed, of `user_args` and 64 bits wide, and whether any other cell did.
LIMITS: Rosetta 2, not an x86-64 processor; `user_args` starts as zeros, so a cell where 0 is written does not show; the theorem's premises on the code at these addresses are not proved (RESULTS-S4-SUDO-START.md).
Exit 0 iff every line's claim holds.
"""
import importlib.util
import os
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(here)
sys.path.insert(0, os.path.join(BF, 'tools'))


def load(n, p):
    s = importlib.util.spec_from_file_location(n, p)
    m = importlib.util.module_from_spec(s)
    sys.modules[n] = m
    s.loader.exec_module(m)
    return m


dom = load('dom', os.path.join(BF, 'tools', 'sudo_p1_domain.py'))
st = load('st', os.path.join(here, 'sudo_test.py'))


def record(S):
    """the cells of `user_args` that differ from the zeros that were there, if S with its last byte made a NUL is written"""
    return {i: v for i, v in enumerate(S[:-1] + [0]) if v}


def main(work):
    os.makedirs(work)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(here, 'run_sudo.c'), '-o', os.path.join(work, 'run_sudo')], check=True)
    X = list(st.inputs().values())
    text = [dom.p1out(k, list(m)) for _, k, m in X]
    cov = [S is not None and len(S) <= size for S, (size, _, _) in zip(text, X)]
    bug = [st.has_bug(x) for x in X]
    stays = [not st.want(st.c_orig, x)[2] for x in X]
    print('inputs %d, %d with the bug; the theorem covers %d: %d without the bug, %d with it' % (len(X), sum(bug), sum(cov), sum(c and not b for c, b in zip(cov, bug)), sum(c and b for c, b in zip(cov, bug))))
    same = sum(a == b for a, b in zip(cov, stays))
    print('covered exactly where the C original stays inside of its memory: %d of %d' % (same, len(X)))
    R = st.call(work, os.path.join(here, 'image'), 'orig', X)
    good = [r[0] == 'DONE' and r[1] == 1 and r[4] == ('2', '0') and not r[3] and S is not None and r[2] == record(S) for r, S in zip(R, text)]
    hit = [i for i in range(len(X)) if cov[i]]
    ok = sum(good[i] for i in hit)
    print('of the covered, the machine code returns `user_args`, leaves the theorem\'s text and changes no other cell on %d of %d' % (ok, len(hit)))
    hb = [i for i in hit if bug[i]]
    right = [dom.N.joinS(list(X[i][2]), X[i][1]) for i in hb]
    wrong = sum(R[i][2] != record(r) for i, r in zip(hb, right))
    print('of the %d with the bug, what it leaves is not the right text on %d' % (len(hb), wrong))
    rest = [i for i in range(len(X)) if not cov[i]]
    ctl = sum(good[i] for i in rest)
    print('control: on the %d that are not covered the same test passes on %d; with one byte of the text changed, on %d of the covered'
          % (len(rest), ctl, sum(R[i][2] == record([text[i][0] ^ 1 or 2] + text[i][1:]) for i in hit if len(text[i]) > 1)))
    held = same == len(X) and ok == len(hit) and wrong == len(hb) > 0 and ctl == 0
    print('SUDO-P1-COVERED-END', 'ok' if held else 'NOT OK')
    return 0 if held else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
