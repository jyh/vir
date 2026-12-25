#!/usr/bin/env python3
"""steps_sudo_any.py: row 1079 (PREDICTIONS-STEPS-P2-ANY, SA6): the instructions of the hardened fixed loop where k asks for MORE arguments than there are and the room runs out first.

usage: python3 -I -B s4/steps_sudo_any.py WORK      (any cwd; WORK is made)      a quarter of a minute

steps_sudo.py counts on s4/'s own inputs, and on each of those the k arguments are there. Here are the calls that only the wider domain has: the same buffers, k one more than the arguments that they hold, and `size` one less than the text (sudo_p2_covered.py's
`short`). The bound is 22121 + 19187 * (the length of `from`), that of `p2_x86j_any_out_steps`. The processor and the interpreter must leave the same record, as in steps_sudo.py, whose code for that is used here and not copied.
LIMITS: those of steps_sudo.py. Exit 0 iff every record is the same, every answer is NULL, none is above the bound, and with half the rate at least one is.
"""
import importlib.util
import os
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(here)
sys.path[:0] = [here, os.path.join(BF, 'tools')]


def load(n, p):
    s = importlib.util.spec_from_file_location(n, p)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    work = sys.argv[1]
    os.makedirs(work, exist_ok=True)
    text = open(os.path.join(here, 'steps_sudo.py'), encoding='utf-8').read()
    stop = 'os.makedirs(work, exist_ok=True)\n'
    assert text.count(stop) == 1, 'REFUSED: steps_sudo.py is not the text that this one reads'
    P = {'__file__': os.path.join(here, 'steps_sudo.py'), '__name__': 'steps_sudo_part'}
    exec(compile(text[:text.index(stop)], 'steps_sudo.py', 'exec'), P)
    go, IMG, A, RATE = P['go'], P['IMG'], P['A_LF'], P['RATE']
    dom = load('sudo_p2_domain', os.path.join(BF, 'tools', 'sudo_p2_domain.py'))
    X = []
    for size, k, m in P['T'].inputs().values():
        n = m.count(0) + 1
        S, dn = dom.p2out(n, list(m))
        assert not dn
        if len(S) > 1:
            X.append((len(S) - 1, n, m))
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', f'{here}/run_sudo.c', '-o', f'{work}/run_sudo'], check=True)
    subprocess.run(['cc', '-O2', '-Wall', f'{here}/steps_sudo.c', '-o', f'{work}/steps_sudo'], check=True)
    native, e1 = go(f'{work}/run_sudo', IMG, X, 4)
    rows, e2 = go(f'{work}/steps_sudo', IMG, X, 4)
    assert native and rows, (e1, e2)
    same = sum(a[:7] == b for a, b in zip(rows, native))
    null = sum(r[0] == 'DONE' and int(r[2], 0) == 0 for r in rows)
    share = sorted((int(r[7]) / (A + RATE * len(x[2])), int(r[7]), len(x[2])) for r, x in zip(rows, X))
    over = sum(s > 1 for s, *_ in share)
    half = sum(c > A + RATE // 2 * n for _, c, n in share)
    print('inputs %d; the same record as the processor on %d; a normal return with NULL on %d' % (len(X), same, null))
    print('above 22121 + 19187 * the length of from: %d; with half the rate: %d' % (over, half))
    print('the share of the bound: largest %.4f (%d instructions, from has %d cells), median %.4f, least %.4f' % (*share[-1], share[len(share) // 2][0], share[0][0]))
    ok = X and same == null == len(X) and not over and half
    print('S4-SUDO-STEPS-ANY-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
