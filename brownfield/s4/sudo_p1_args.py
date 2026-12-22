#!/usr/bin/env python3
"""sudo_p1_args.py: row 1084 (PREDICTIONS-SUDO-P1-ARGS, PA4): the machine code of the ORIGINAL loop compiled WITH bounds checks (image/sudo-origchk), on s4/'s calls with the caller's `size`, against the cases of `p1c_ran_args`.

usage: python3 -I -B s4/sudo_p1_args.py WORK      (any cwd; WORK must not exist: the runner, the jobs)      a few seconds

An argument is hit if it ends in a backslash that no other backslash escapes: `hits` below, written after the Lean `hitsBug` and compared with has_bug of sudo_test.py. The right text is written here from the arguments (`spaced`) and compared with p2out of tools/sudo_p2_domain.py, the fixed loop's.
Exit 0 iff every line's claim holds.
LIMITS: Rosetta 2, not an x86-64 processor; `user_args` starts as zeros, so a cell that the runner does not print holds 0: whether the loop wrote that 0 is not seen.
"""
import importlib.util
import os
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
SPACE = {32, 9, 10, 11, 12, 13}


def load(name, path):
    s = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def hits(a):
    if len(a) < 2:
        return a == [92]
    return hits(a[2:]) if a[0] == 92 and a[1] not in SPACE else hits(a[1:])


def unesc(a):
    if len(a) < 2:
        return a
    return [a[1]] + unesc(a[2:]) if a[0] == 92 and a[1] not in SPACE else [a[0]] + unesc(a[1:])


def main(work):
    st = load('st', os.path.join(here, 'sudo_test.py'))
    P2 = load('p2', os.path.join(os.path.dirname(here), 'tools', 'sudo_p2_domain.py'))
    os.makedirs(work)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(here, 'run_sudo.c'), '-o', os.path.join(work, 'run_sudo')], check=True)
    X = [x for x in st.inputs().values() if x[0] > 0 and x[1] > 0 and st.callers_size(x)]
    args = [[list(a) for a in m.split(b'\0')[:k]] for _, k, m in X]
    hit = [any(hits(a) for a in as_) for as_ in args]
    text = [sum((unesc(a) + [32] for a in as_), [])[:-1] + [0] for as_ in args]
    same = sum(h == st.has_bug(x) for h, x in zip(hit, X))
    fixed = sum(t == list(P2.p2out(x[1], list(x[2]))[0])[:-1] + [0] for t, x in zip(text, X))
    print('calls with the `size` that the caller computes: %d; an argument is hit on %d; `hits` as has_bug on %d; the right text as the fixed loop\'s on %d' % (len(X), sum(hit), same, fixed))
    R = st.call(work, os.path.join(here, 'image'), 'origchk', X)

    def cell(i, j):
        return R[i][2].get(j, 0)
    right = [i for i in range(len(X)) if R[i][0] == 'DONE' and all(cell(i, j) == b for j, b in enumerate(text[i]))]
    clean = [i for i in range(len(X)) if not hit[i]]
    normal = [i for i in range(len(X)) if hit[i] and R[i][0] == 'DONE']
    fault = [i for i in range(len(X)) if hit[i] and R[i][0] == 'FAULT']
    nul = sum(any(b == 92 and cell(i, j) == 0 for j, b in enumerate(text[i])) for i in normal)
    around = sum(not r[3] and not st.outside(x, r[2]) for r, x in zip(R, X))
    print('no argument is hit: %d, and the right text came back on %d; the two are the same calls: %s' % (len(clean), len(right), clean == right))
    print('one is hit: FAULT on %d, a normal return on %d; on these a NUL stands where the right text has a backslash: %d' % (len(fault), len(normal), nul))
    print('nothing around `user_args` changed, and nothing in `from`: %d of %d' % (around, len(X)))
    free = sum(any(b == 92 and cell(i, j) == 0 for j, b in enumerate(text[i])) for i in clean)
    print('control: such a NUL on the calls where no argument is hit: %d of %d (%d of them have a backslash in the right text)' % (free, len(clean), sum(92 in text[i] for i in clean)))
    ok = len(X) == same == fixed == around == 803 and clean == right and (len(clean), len(normal), len(fault)) == (503, 46, 254) and nul == 46 and free == 0
    print('SUDO-P1-ARGS-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
