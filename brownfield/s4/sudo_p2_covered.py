#!/usr/bin/env python3
"""sudo_p2_covered.py: row 1075 (PREDICTIONS-S4-SUDO-RAN-FIXED, RF5): the machine code of the FIXED loop, the plain program (image/sudo-fixed) and the hardened one (image/sudo-fixedj), run on the inputs that `p2_ran` and `p2j_ran` cover, against the answer and the cells that the theorems give.

usage: python3 -I -B s4/sudo_p2_covered.py WORK      (any cwd; WORK must not exist: the runners, the jobs)      half a minute

The inputs and the reader of the runner's lines are sudo_test.py's; (S, dn) is `p2out` of tools/sudo_p2_domain.py, which the spec check of row 1071 holds against the Lean `p2Out`. `from` is the packed arguments with what lies behind them, and nothing more.
Covered: `size` at least 1 (`user_args` has `size` cells here, and the theorem wants one), k not 0, and `Safe`: done and S fits, or `size` less than the length of S.
A second set, not in the pin (Addendum 2): on every input of s4/ the k arguments are there. `short` asks for one argument more than there is, with the largest `size` that is safe, one less than the text: the room runs out before `from` does, and the loop returns NULL. On these too both theorems apply.
Each program runs twice, with `user_args` full of 0x77 and full of zeros before the call: the runner prints the cells that changed, so a byte that is the filling does not show, and no byte is both.
LIMITS: Rosetta 2, not an x86-64 processor. The two buffers have MARK cells of a pattern before and behind them, and only those are looked at. A write of what was there does not show.
Exit 0 iff every line's claim holds.
"""
import importlib.util
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(here)
sys.path.insert(0, os.path.join(BF, 'tools'))
FILL = {'77': 0x77, '00': 0}
WAS = 'u0[i] = j >= 0 && j < (int)size ? 0 : PAT;'


def load(n, p):
    s = importlib.util.spec_from_file_location(n, p)
    m = importlib.util.module_from_spec(s)
    sys.modules[n] = m
    s.loader.exec_module(m)
    return m


dom = load('dom2', os.path.join(BF, 'tools', 'sudo_p2_domain.py'))
st = load('st', os.path.join(here, 'sudo_test.py'))


def spec(x):
    """(covered, the answer, the bytes written) as the theorems say it"""
    size, k, m = x
    S, dn = dom.p2out(k, list(m))
    fits = dn and len(S) <= size
    return size > 0 and k > 0 and (fits or size < len(S)), int(fits), S[:-1] + [0] if fits else S[:size]


def record(b, fill):
    return {i: v for i, v in enumerate(b) if v != fill}


def short(X):
    out = []
    for _, _, m in X:
        k = m.count(0) + 1
        S, dn = dom.p2out(k, list(m))
        assert not dn
        if len(S) > 1:
            out.append((len(S) - 1, k, m))
    return out


def runner(work, tag, part):
    """run_sudo.c with another filling, in a directory of its own (`call` writes its jobs there)"""
    d = os.path.join(work, tag + part)
    os.makedirs(d)
    with open(os.path.join(here, 'run_sudo.c'), encoding='utf-8') as f:
        c = f.read()
    assert c.count(WAS) == 1, 'REFUSED: run_sudo.c does not fill `user_args` as it did'
    with open(os.path.join(d, 'run_sudo.c'), 'x', encoding='utf-8') as f:
        f.write(c.replace(WAS, WAS.replace('? 0 :', '? %d :' % FILL[tag])))
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', os.path.join(d, 'run_sudo.c'), '-o', os.path.join(d, 'run_sudo')], check=True)
    return d


def main(work):
    os.makedirs(work)
    X = list(st.inputs().values())
    T = [spec(x) for x in X]
    bug = [st.has_bug(x) for x in X]
    hit = [i for i, t in enumerate(T) if t[0]]
    null = [i for i in hit if not T[i][1]]
    n0 = sum(x[0] == 0 for x in X)
    counts = (len(X), len(hit), n0, len(hit) - len(null), len(null), sum(bug[i] for i in hit), sum(bug[i] for i in null))
    print('inputs %d; the theorems cover %d; `size` is 0 on %d; of the covered %d return `user_args` and %d NULL; %d have the bug\'s input, %d of them among the NULLs' % counts)
    held = len(hit) + n0 == len(X) and len(null) > 0 and len(hit) > len(null) and all(dom.p2out(k, list(m))[1] for _, k, m in X)
    Y = short(X)
    U = [spec(x) for x in Y]
    print('short: %d inputs with one argument more than there is and `size` one less than the text; the theorems cover %d, NULL on %d' % (len(Y), sum(t[0] for t in U), sum(not t[1] for t in U)))
    held = held and len(Y) > 0 and all(t[0] and not t[1] for t in U)
    sets = {'': (X, T, hit), '-short': (Y, U, range(len(Y)))}
    jobs = [(p, tag, part) for part in sets for p in ('fixed', 'fixedj') for tag in FILL]
    dirs = {(tag, part): runner(work, tag, part) for tag in FILL for part in sets}
    with ThreadPoolExecutor(len(jobs)) as ex:
        got = dict(zip(jobs, ex.map(lambda j: st.call(dirs[j[1:]], os.path.join(here, 'image'), j[0], sets[j[2]][0]), jobs)))

    def good(r, t, fill, b=None):
        return r[0] == 'DONE' and r[1] == t[1] and r[4][1] == '0' and not r[3] and r[2] == record(t[2] if b is None else b, fill)
    for (p, tag, part), R in got.items():
        f, (_, T, hit) = FILL[tag], sets[part]
        ok = sum(good(R[i], T[i], f) for i in hit)
        ans = sum(good(R[i], (1, 1 - T[i][1], T[i][2]), f) for i in hit)
        less = sum(good(R[i], T[i], f, T[i][2][:-1]) for i in hit if T[i][2][-1] != f)
        shows = sum(T[i][2][-1] != f for i in hit)
        print('%-12s user_args full of 0x%s: the answer and the cells of the theorem, and no other change, on %d of %d; controls: with the other answer on %d, with the last byte not written on %d of the %d where it shows' % (p + part, tag, ok, len(hit), ans, less, shows))
        held = held and ok == len(hit) and ans == 0 and less == 0 and shows > 0
    print('SUDO-P2-COVERED-END', 'ok' if held else 'NOT OK')
    return 0 if held else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
