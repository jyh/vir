#!/usr/bin/env python3
"""sudo_p2_domain.py: row 1066 (PREDICTIONS-SUDO-P2-DOMAIN): on which inputs is the FIXED loop of sudo 1.9.5p2 (object-SUDO/unescape_packed_fixed.c) safe, exactly, and what does it return there? No Lean is run.

usage: python3 -I -B tools/sudo_p2_domain.py OUTDIR      (any cwd; OUTDIR must not exist: the binary and the cases)      under a minute, four processes

The spec is `p2out` and `said` below. It is compared with a loop written from the C, with the native C at -O0 between two pages that cannot be touched, and with T's plain --movechk term in T's interpreter.
LIMITS: cells over four byte values, strings of at most 5; -O0 and one compiler; k = 0 is left out (there the loop writes in front of `user_args`); an access in FRONT of a buffer is not caught by the guard pages.
Exit 0 iff every prediction holds.
"""
import importlib.util
import itertools
import os
import subprocess
import sys
from collections import Counter
from multiprocessing import Pool

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
spec = importlib.util.spec_from_file_location('dom', os.path.join(HERE, 'sudo_p1_domain.py'))
dom = importlib.util.module_from_spec(spec)
sys.modules['dom'] = dom
spec.loader.exec_module(dom)
FILL, SP = dom.FILL, {9, 10, 11, 12, 13, 32}


def p2out(k, l, eats=False):
    """(what is written with room without end, whether the k arguments come to their end). eats: W2, a backslash before a NUL passes over it"""
    out, i = [], 0
    while k:
        if i >= len(l) or (l[i] == 92 and i + 1 >= len(l)):
            return out, False
        if l[i] == 0:
            out.append(32)
            k, i = k - 1, i + 1
        elif l[i] == 92 and (l[i + 1] != 0 or eats) and l[i + 1] not in SP:
            out.append(l[i + 1])
            i += 2
        else:
            out.append(l[i])
            i += 1
    return out, True


def said(case, wrong=None):
    """('UA' | 'NULL', cells) or ('FAULT', buffer, index)"""
    k, size, Lu, fb = case
    S, done = p2out(k, fb, wrong == 'W2')
    N = len(S)
    if wrong == 'W1':
        safe = done
    elif wrong == 'W4':
        safe = done and N <= Lu
    else:
        safe = (done and N <= Lu) or (size < N and size <= Lu)
    if not safe:
        return ('FAULT', 'user_args', Lu) if N > Lu else ('FAULT', 'from', len(fb))
    if done and (N < size if wrong == 'W3' else N <= size):
        w = S[:-1] + [0]
        return ('UA', w + [FILL] * (Lu - N))
    w = S[:size]
    return ('NULL', (w + [FILL] * (Lu - len(w)))[:Lu])


def c_loop(case):
    """the C's statements, one by one"""
    k, size, Lu, fb = case
    F, U = dict(enumerate(fb)), {j: FILL for j in range(Lu)}
    f = to = 0
    while k != 0:
        while True:
            if f not in F:
                return ('FAULT', 'from', f)
            if F[f] == 0:
                break
            if F[f] == 92:
                if f + 1 not in F:
                    return ('FAULT', 'from', f + 1)
                if F[f + 1] != 0 and F[f + 1] not in SP:
                    f += 1
            if (size - to) % 2 ** 64 < 1:
                return ('NULL', [U[j] for j in range(Lu)])
            if to not in U:
                return ('FAULT', 'user_args', to)
            U[to] = F[f]
            to, f = to + 1, f + 1
        if (size - to) % 2 ** 64 < 1:
            return ('NULL', [U[j] for j in range(Lu)])
        if to not in U:
            return ('FAULT', 'user_args', to)
        U[to] = 32
        to, k, f = to + 1, k - 1, f + 1
    U[to - 1] = 0
    return ('UA', [U[j] for j in range(Lu)])


def driver():
    """row 1059's driver with the cells of user_args apart from `size`, and NULL told from another pointer"""
    s = dom.DRIVER
    for a, b in (('size_t k, size; char', 'size_t k, size, cells; char'), ('"%zu %zu %4095s", &k, &size, hex) < 2', '"%zu %zu %zu %4095s", &k, &size, &cells, hex) < 3'), ('*ua = ue - size;', '*ua = ue - cells;'),
                 ('memset(ua, 0xAA, size);', 'memset(ua, 0xAA, cells);'), ('r == ua ? "UA" : "OTHER"', 'r == ua ? "UA" : r ? "OTHER" : "NULL"'), ('j < size; j++) printf', 'j < cells; j++) printf')):
        assert s.count(a) == 1, (s.count(a), a)
        s = s.replace(a, b)
    return s


def native(outdir, pop):
    drv, exe = os.path.join(outdir, 'driver.c'), os.path.join(outdir, 'p2')
    with open(drv, 'x', encoding='utf-8') as f:
        f.write(driver())
    subprocess.run(['clang', '-O0', '-o', exe, drv, os.path.join(dom.OBJ, 'unescape_packed_fixed.c')], check=True, capture_output=True)
    r = subprocess.run([exe], input=''.join('%d %d %d %s\n' % (k, size, Lu, bytes(fb).hex()) for k, size, Lu, fb in pop), capture_output=True, text=True, check=True)
    out = []
    for ln in r.stdout.split('\n')[:-1]:
        w = ln.split(' ')
        out.append(('FAULT', w[1], int(w[2])) if w[0] == 'FAULT' else (w[0], list(bytes.fromhex(w[1]))))
    return out


def init():
    global T, PROG
    T = dom.I5.load_T()
    PROG = T.translate(open(os.path.join(dom.OBJ, 'unescape_packed_fixed.O0.ll'), encoding='utf-8').read(), poison=False, layer=True, nodefault=True, movechk=True)[0]


def term(case):
    k, size, Lu, fb = case
    if Lu == 0 or not fb:
        return None
    n = len(fb)
    H = dict(enumerate(fb))
    H.update({n + j: FILL for j in range(Lu)})
    r = T.interp(PROG, {'user_args': ('cap', n), 'size': size, 'from': ('cap', 0), 'k': k}, {'H': H, 'R': {0: n, n: Lu}})
    if r[0] == 'done':
        v = r[1]
        return ('UA' if 'True' in repr(v) else 'NULL', [r[3]['H'][n + j] % 256 for j in range(Lu)])
    w = r[1].split()
    return ('FAULT', {0: 'from', n: 'user_args'}[int(w[-2][2:])], int(w[-1][2:])) if r[0] == 'stuck' and w[0] == 'load' else r[:2]


def diff(name, a, b):
    bad = [i for i, (x, y) in enumerate(zip(a, b)) if x is not None and x != y]
    print('  %s: %d differ%s' % (name, len(bad), '' if not bad else '; the first: %r' % ((POP[bad[0]], a[bad[0]], b[bad[0]]),)))
    return len(a) == len(b) and not bad


def main(outdir):
    global POP
    os.makedirs(outdir)
    POP = [(k, size, Lu, list(s)) for n in range(6) for s in itertools.product((0, 97, 92, 32), repeat=n) for k in range(1, s.count(0) + 2) for Lu in range(n + 3) for size in sorted({Lu, Lu + 1, max(Lu - 1, 0)})]
    want = [said(c) for c in POP]
    print('%d cases: %s' % (len(POP), dict(Counter(w[0] if w[0] != 'FAULT' else 'FAULT ' + w[1] for w in want))))
    ok = diff('SY1 the loop written from the C', [c_loop(c) for c in POP], want)
    ok &= diff('SY2 the native C', native(outdir, POP), want)
    with Pool(4, init) as pool:
        tr = pool.map(term, POP, 512)
    ok &= diff('SY3 T\'s term (%d not run: an empty buffer)' % sum(t is None for t in tr), tr, want)
    d4 = sum(p2out(k, fb)[1] != (fb.count(0) >= k) for k, _, _, fb in POP)
    print('  SY4 "done" against "at least k NULs": %d differ' % d4)
    eq = [(c, w) for c, w in zip(POP, want) if c[1] == c[2]]
    there = [w for c, w in eq if c[3].count(0) >= c[0]]
    less = Counter(w[0] for c, w in eq if c[3].count(0) < c[0])
    print('  SY5 size = Lu: with the k arguments there %d of %d fault; with fewer NULs %s' % (sum(w[0] == 'FAULT' for w in there), len(there), dict(less)))
    ok &= d4 == 0 and not any(w[0] == 'FAULT' for w in there) and less['NULL'] > 0 and less['UA'] == 0
    old = [dom.said(dom.p1out(c[0], c[3]), c[2]) for c, _ in eq]
    both = [(c, w, o) for (c, w), o in zip(eq, old) if o is not None]
    sub = sum(w[0] == 'FAULT' for _, w, _ in both)
    same = [w == ('UA', o) for _, w, o in both]
    bug = [any(dom.I5.hitsBug(a) for a in dom.I5.args_of(c[3], c[0])) for c, _, _ in both]
    print('  SY6 size = Lu: the old loop is safe on %d; the fixed one faults on %d of them; they return the same on %d, and %d hit the bug; "the same" is "no hit" on %d' % (len(both), sub, sum(same), sum(bug), sum(a != b for a, b in zip(same, bug))))
    ok &= sub == 0 and all(a != b for a, b in zip(same, bug)) and any(bug)
    red = {w: sum(said(c, w) != x for c, x in zip(POP, want)) for w in ('W1', 'W2', 'W3', 'W4')}
    print('  SY7 the wrong specs differ on: %s' % red)
    ok &= all(red.values())
    print('VERDICT: %s' % ('ALL HOLD' if ok else 'NOT ALL'))
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
