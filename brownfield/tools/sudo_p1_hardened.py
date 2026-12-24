"""sudo_p1_hardened.py: row 1062 (the non-author read of rows 1061, 1064 and 1065): what the two RESULTS-SUDO-P1-EXACT pages say of RUNS, asked of the HARDENED term (the census of row 1059 ran the plain one).

usage: python3 -I -B tools/sudo_p1_hardened.py OUTDIR  (any cwd)      (OUTDIR must not exist: the native binary)      under a minute, four processes

1. The closed input of S2B/ClosedBug.lean (backslash, NUL, `a`, NUL, 12 times `x`; k = 1; 4 cells): the native C, T's plain term, T's hardened term. RESULTS-SUDO-P1-EXACT-J said "one run of each, not proved" and named no log.
2. The hardened term (`--cap-var --poison-join --movechk-formed`) on EVERY string of cells over {NUL, a, backslash, space} of length 1 to 5, every k from 1 to its NULs + 1, every D from 1 to its length + 2, against `p1out`: the value, and where it faults.
3. On those that hit the bug and return: is the right text ever in the first cells, whatever is behind it (part 2 of attempts/Read1062Probe.lean); and is the C STRING in `user_args` ever the right one.
LIMITS: T's interpreter, not Lean; cells are bytes; -O0 and one compiler for part 1.
"""
import importlib.util
import itertools
import os
import sys
from collections import Counter
from multiprocessing import Pool

sys.dont_write_bytecode = True
BF, OUT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))), sys.argv[1]
sys.path.insert(0, os.path.join(BF, 'tools'))
spec = importlib.util.spec_from_file_location('dom', os.path.join(BF, 'tools', 'sudo_p1_domain.py'))
dom = importlib.util.module_from_spec(spec)
sys.modules['dom'] = dom
spec.loader.exec_module(dom)
FLAGS = {'plain': dict(poison=False, layer=True, nodefault=True, movechk=True),
         'hardened': dict(poison=False, layer=True, nodefault=True, movechk=True, capvar=True, poison_join=True, movechk_formed=True)}
P = {}


def init():
    global T
    T = dom.I5.load_T()
    text = open(os.path.join(BF, 'object-SUDO', 'unescape_packed.O0.ll'), encoding='utf-8').read()
    for n, f in FLAGS.items():
        P[n] = T.translate(text, **f)[0]


def run(which, k, D, fb):
    """('UA', cells) or ('FAULT', buffer, index)"""
    n = len(fb)
    H = dict(enumerate(fb))
    H.update({n + j: dom.FILL for j in range(D)})
    r = T.interp(P[which], {'user_args': ('cap', n), 'size': D, 'from': ('cap', 0), 'k': k}, {'H': H, 'R': {0: n, n: D}})
    if r[0] == 'done':
        return ('UA', [r[3]['H'][n + j] % 256 for j in range(D)], [r[3]['H'][j] for j in range(n)] == list(fb))
    if r[0] != 'stuck':
        return (r[0],)
    w = r[1].split()
    p, i = int(w[-2][2:]), int(w[-1][2:])
    return ('FAULT', {0: 'from', n: 'user_args'}[p], i)


def one(case):
    k, D, fb = case
    S = dom.p1out(k, fb)
    r = run('hardened', k, D, fb)
    if S is not None and len(S) <= D:
        ok = r == ('UA', S[:-1] + [0] + [dom.FILL] * (D - len(S)), True)
    else:
        ok = r[0] == 'FAULT' and r[2] == (len(fb) if r[1] == 'from' else D)
    right = dom.N.joinS(fb, k) if fb.count(0) >= k else None
    bug = right is not None and any(dom.I5.hitsBug(a) for a in dom.I5.args_of(fb, k))
    tag = 'faults in %s' % r[1] if r[0] == 'FAULT' else 'returns'
    same = cstr = False
    if bug and r[0] == 'UA':
        want = right[:-1] + [0]
        same = r[1][:len(want)] == want
        cut = r[1].index(0)
        cstr = r[1][:cut] == want[:want.index(0)]
    return ok, tag, bug, same, cstr, len(right) if right is not None else -1


def main():
    os.makedirs(OUT)
    init()
    fb = [92, 0, 97, 0] + [120] * 12
    nat = dom.native(OUT, 'closed', [(1, 4, fb)])[0]
    print('1. native   ', nat)
    for w in ('plain', 'hardened'):
        print('1. %-9s' % w, run(w, 1, 4, fb))
    print('1. p1out    ', dom.p1out(1, fb), ' right text', dom.N.joinS(fb, 1))
    pop = [(k, D, list(s)) for n in range(1, 6) for s in itertools.product((0, 97, 92, 32), repeat=n) for k in range(1, s.count(0) + 2) for D in range(1, n + 3)]
    with Pool(4, init) as pool:
        res = pool.map(one, pop, 256)
    print('2. %d cases, %d differ from p1out in the value, the cells of `from` or the place of the fault' % (len(pop), sum(not r[0] for r in res)))
    for key, c in sorted(Counter((r[1], 'hits the bug' if r[2] else 'no hit, or fewer than k NULs') for r in res).items()):
        print('   %-22s %-30s %6d' % (key + (c,)))
    b = [r for r in res if r[2] and r[1] == 'returns']
    print('3. of the %d that hit the bug and return: %d have the right text in the first cells, %d hold the right C string' % (len(b), sum(r[3] for r in b), sum(r[4] for r in b)))
    # the check can fail: a spec in which the escaped NUL ends its argument
    bad = sum(1 for (k, D, s) in pop[::7] if (dom.p1out(k, s, 'end') or [None] * 99) != (dom.p1out(k, s) or [None] * 99))
    print('   control: the wrong spec "end" differs from p1out on %d of every seventh case' % bad)


if __name__ == '__main__':
    main()
