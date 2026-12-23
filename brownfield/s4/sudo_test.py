#!/usr/bin/env python3
"""sudo_test.py pairs OUT             the (size, k) pairs that the test uses, for EmitSudo.lean
sudo_test.py sites LISTING DIFF OUT   the two fields to patch, from Lean's own lists; refuses if any pair's program differs anywhere else
sudo_test.py run WORK DIR             DIR has sudo-NAME.P.bin and sudo-NAME.sites.tsv for the four programs. SD3 to SD11, then the controls SDX1 to SDX5
The inputs, and what each program must do to the memory, are PREDICTIONS-S4-SUDO.md's. Exit 0 iff every prediction about the runs holds."""
import collections, os, random, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
BASE, BACK = 0x200000000000, 92
SPACE = {32, 9, 10, 11, 12, 13}


def packed(args, behind=None):
    """(size as sudo's caller computes it, k, the memory of the arguments)"""
    m = b''.join(a + b'\0' for a in args)
    return sum(len(a) + 1 for a in args), len(args), m + (behind + b'\0' if behind is not None else b'')


def inputs():
    r = random.Random(3156)
    out = {'V1': packed([b'\\', b'x']), 'V2': packed([b'\\', b'x'], b'AAAA'), 'V3': packed([b'a', b'b'])}
    for i in range(600):
        args = [bytes(r.choice(b'ab \\') for _ in range(r.randrange(9))) for _ in range(r.randrange(1, 5))]
        out[f'r{i}'] = packed(args, bytes(r.choice(b'abcdAB \\') for _ in range(r.randrange(13))))
    r = random.Random(31562)                                       # addendum 1: a size below the caller's
    for i in range(200):
        args = [bytes(r.choice(b'ab \\') for _ in range(r.randrange(9))) for _ in range(r.randrange(1, 5))]
        size, k, m = packed(args, bytes(r.choice(b'abcdAB \\') for _ in range(r.randrange(13))))
        out[f's{i}'] = r.randrange(size), k, m
    wide = bytes(range(1, 256)) + b'\t\n\v\f\r ' * 8 + b'\\' * 120     # addendum 1: every byte, with white space and backslashes often
    for i in range(200):
        args = [bytes(r.choice(wide) for _ in range(r.randrange(9))) for _ in range(r.randrange(1, 5))]
        out[f'w{i}'] = packed(args, bytes(r.choice(wide) for _ in range(r.randrange(13))))
    return out


def callers_size(x):
    size, k, m = x
    return size == sum(len(a) + 1 for a in m.split(b'\0')[:k])


def has_bug(x):
    """an argument whose last backslash is not itself escaped: the loop of 1.9.5p1 meets a backslash with the argument's end behind it"""
    size, k, m = x
    for a in m.split(b'\0')[:k]:
        i = 0
        while i < len(a):
            if a[i] == BACK and i + 1 == len(a):
                return True
            i += 2 if a[i] == BACK and a[i + 1] not in SPACE else 1
    return False


class Run:
    """a C function's reads and writes; the cells behind the arguments hold 0"""
    def __init__(self, x):
        self.size, self.k, self.m = x
        self.w, self.bad = {}, False

    def rd(self, i):
        self.bad |= i >= len(self.m)
        return self.m[i] if i < len(self.m) else 0

    def wr(self, i, v):
        self.bad |= not 0 <= i < self.size
        self.w[i] = v


def c_orig(x):
    """unescape_packed.c, line by line"""
    s, to, f = Run(x), 0, 0
    for _ in range(s.k):
        while s.rd(f):
            if s.rd(f) == BACK and s.rd(f + 1) not in SPACE:
                f += 1
            s.wr(to, s.rd(f))
            to, f = to + 1, f + 1
        s.wr(to, 32)
        to, f = to + 1, f + 1
    s.wr(to - 1, 0)
    return s, 1


def c_fixed(x, test_end=True, test_room=True):
    """unescape_packed_fixed.c, line by line; test_end=False leaves out `from[1] != '\\0'` (SDX2), test_room=False the two returns of NULL (SDX5)"""
    s, to, f = Run(x), 0, 0
    for _ in range(s.k):
        while s.rd(f):
            if s.rd(f) == BACK and (s.rd(f + 1) or not test_end) and s.rd(f + 1) not in SPACE:
                f += 1
            if s.size - to < 1 and test_room:
                return s, 0
            s.wr(to, s.rd(f))
            to, f = to + 1, f + 1
        if s.size - to < 1 and test_room:
            return s, 0
        s.wr(to, 32)
        to, f = to + 1, f + 1
    s.wr(to - 1, 0)
    return s, 1


def want(c, x, **kw):
    """(the answer, the cells that the C function leaves changed, whether it left its memory)"""
    s, ans = c(x, **kw)
    return ans, {i: v for i, v in s.w.items() if not (0 <= i < s.size and v == 0)}, s.bad


def call(work, d, name, X):
    with open(f'{work}/jobs-{name}.bin', 'wb') as f:
        for size, k, m in X:
            f.write(struct.pack('<QQQ', size, k, len(m)) + m)
    r = subprocess.run([f'{work}/run_sudo', f'{d}/sudo-{name}.P.bin', f'{d}/sudo-{name}.sites.tsv', f'{work}/jobs-{name}.bin'], capture_output=True, text=True)
    rows = [l.split('\t') for l in r.stdout.splitlines()]
    assert r.returncode == 0 and len(rows) == len(X), (r.returncode, len(rows), r.stderr[:200])
    out = []
    for v, n, a0, a1, e, st, ch in rows:
        cells = {} if ch == '-' else dict((c.split(':')[0], int(c.split(':')[1])) for c in ch.split(','))
        out.append((v, int(a0) if v == 'DONE' else None, {int(c[1:]): x for c, x in cells.items() if c[0] == 'u'}, any(c[0] == 'a' for c in cells), (n, a1)))
    return out


def native(work, name, X):
    """the C function, compiled by clang: [(answer, the bytes that changed)]"""
    exe = f'{work}/native-{name}'
    subprocess.run(['cc', '-O0', '-w', f'{here}/native_sudo.c', f'{here}/../object-SUDO/{name}.c', '-o', exe], check=True)
    with open(f'{work}/native.bin', 'wb') as f:
        for size, k, m in X:
            f.write(struct.pack('<QQQ', size, k, len(m)) + m)
    rows = [l.split('\t') for l in subprocess.run([exe, f'{work}/native.bin'], capture_output=True, text=True, check=True).stdout.splitlines()]
    assert len(rows) == len(X)
    return [(int(a), {} if c == '-' else {int(x.split(':')[0]): int(x.split(':')[1]) for x in c.split(',')}) for a, c in rows]


def outside(x, cells):
    return {i: v for i, v in cells.items() if not 0 <= i < x[0]}


def same(x, row, c, **kw):
    ans, cells, _ = want(c, x, **kw)
    return row[0] == 'DONE' and row[1] == ans and row[2] == cells and not row[3] and row[4] == ('2', '0')


def main(work, d):
    os.makedirs(work, exist_ok=True)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', f'{here}/run_sudo.c', '-o', f'{work}/run_sudo'], check=True)
    I = inputs()
    names, X = list(I), list(I.values())
    bug = [has_bug(x) for x in X]
    four = ('fixed', 'fixedj', 'orig', 'origchk')
    with ThreadPoolExecutor(4) as e:
        R = dict(zip(four, e.map(lambda p: call(work, d, p, X), four)))
    n = len(X)
    a, aj = (sum(same(x, r, c_fixed) and not outside(x, r[2]) for x, r in zip(X, R[p])) for p in ('fixed', 'fixedj'))
    print(f'inputs {n}: {sum(bug)} with the bug, {n - sum(bug)} without')
    print(f'SD3 and SD8, as the fixed C function, and nothing outside user_args changes: fixed {a}, fixedj {aj} of {n}')
    null = [i for i in range(n) if want(c_fixed, X[i])[0] == 0]
    nl = [sum(R[p][i][1] == 0 for i in null) for p in ('fixed', 'fixedj')]
    print(f'SD9 the fixed C function returns NULL on {len(null)} inputs; fixed does so on {nl[0]} of them, fixedj on {nl[1]}')
    two = {p: sum(r[4] == ('2', '0') for r in R[p] if r[0] == 'DONE') for p in R}
    done = {p: sum(r[0] == 'DONE' for r in R[p]) for p in R}
    print(f'SD10 runs that end DONE with two words, the second 0: {two} of {done}')
    N = {nm: native(work, nm, X) for nm in ('unescape_packed', 'unescape_packed_fixed')}
    py = [sum(want(c, x)[:2] == m for x, m in zip(X, N[nm])) for nm, c in (('unescape_packed', c_orig), ('unescape_packed_fixed', c_fixed))]
    print(f'SD11 the C compiled by clang and the Python copy agree: the original on {py[0]} of {n}, the fixed one on {py[1]}')
    nb = [i for i in range(n) if not bug[i] and callers_size(X[i])]
    b = sum(R['orig'][i][:3] == R['fixed'][i][:3] for i in nb)
    print(f'SD4 original, no bug in the input and the caller\'s size: the same answer and memory as the fixed one: {b} of {len(nb)}')
    over = [i for i in range(n) if outside(X[i], want(c_orig, X[i])[1])]
    c = sum(same(X[i], R['orig'][i], c_orig) and bool(outside(X[i], R['orig'][i][2])) for i in over)
    v2 = outside(X[1], R['orig'][1][2])
    print(f'SD5 original: the C function writes behind the buffer on {len(over)} inputs; the compiled one writes the same cells there on {c}; V2: {v2}; the most cells behind: '
          f'{max(len(outside(X[i], R["orig"][i][2])) for i in over)}')
    rest = sum(same(X[i], R['orig'][i], c_orig) for i in range(n))
    print(f'    original, every input: the same as the C function on {rest} of {n}')
    left = [i for i in range(n) if want(c_orig, X[i])[2]]
    e = sum(R['origchk'][i][0] == 'FAULT' and not outside(X[i], R['origchk'][i][2]) and not R['origchk'][i][3] for i in left)
    g = sum(same(X[i], R['origchk'][i], c_orig) for i in range(n) if i not in left)
    print(f'SD6 original, checked: the C function leaves its memory on {len(left)} inputs; the checked program ends in FAULT, with nothing outside user_args changed, on {e}; '
          f'on the other {n - len(left)} it is the C function on {g}')
    print('    verdicts:', {p: dict(collections.Counter(r[0] for r in R[p])) for p in R})
    x1 = sum(same(X[i], R['fixed'][i], c_orig) for i in over)
    x2 = sum(same(x, r, c_fixed, test_end=False) for x, r in zip(X, R['fixed']))
    x3 = sum(R['orig'][i][0] == 'DONE' and not outside(X[i], {}) for i in over)
    print(f'SDX1 the fixed program in the place of the original: as the original C function on {x1} of those {len(over)}; SDX2 the fixed C function without its test: {x2} of {n}; '
          f'SDX3 without a look at the cells behind the buffer, the original ends DONE on {x3} of {len(over)}')
    x5 = sum(same(x, r, c_fixed, test_room=False) for x, r in zip(X, R['fixed']))
    img = bytearray(open(f'{d}/sudo-fixed.P.bin', 'rb').read())
    assert img[267346:267356] == b'\x48\xb8' + bytes(8)              # movabs rax, 0
    img[267348] = 1
    open(f'{work}/sudo-m4.P.bin', 'wb').write(img)
    open(f'{work}/sudo-m4.sites.tsv', 'w').write(open(f'{d}/sudo-fixed.sites.tsv').read())
    M4 = call(work, work, 'm4', X)
    x4 = sum(r[4] != ('2', '0') for r in M4 if r[0] == 'DONE')
    print(f'SDX4 a wrong constant in the fixed program: the second word is not 0 in {x4} of {n} runs; SDX5 the fixed C function without its tests of the room: {x5} of {n}')
    ok = a == aj == n and nl == [len(null)] * 2 and len(null) >= 100 and two == done and py == [n, n] and x4 > 0 and x5 < n
    ok = ok and b == len(nb) and c == len(over) > 0 and bool(v2) and e == len(left) > 0 and g == n - len(left) and x1 < len(over) and x2 < n and x3 > 0
    print('S4-SUDO-RUN-END', 'ok' if ok else 'NOT OK')
    return 0 if ok else 1


def pairs():
    return list(dict.fromkeys((x[0], x[1]) for x in inputs().values()))


def sites(listing, diff, out):
    rows = [l.rstrip('\n').split('\t') for l in open(diff)]
    P = pairs()
    assert [(int(a), int(b)) for a, b, *_ in rows] == P, 'the pairs are not the test\'s'
    at = {0: set(), 1: set()}
    for a, b, *d in rows:
        moved = [j for j in (0, 1) if (int(a), int(b))[j] != P[0][j]]
        assert len(d) == len(moved), ('differs elsewhere', a, b, d)
        for j, x in zip(moved, d):
            p, q, ln, text = x.split('|')
            assert p == q and ln == '10' and text == f'movabs rax, {(a, b)[j]}', ('another kind of difference', x)
            at[j].add(int(p))
    assert len(at[0]) == len(at[1]) == 1, at
    L = {int(l.split('\t')[1]): l.split('\t')[3] for l in open(listing, encoding='utf-8') if l.startswith('P\t')}
    with open(out, 'w') as f:
        for j, nm in enumerate(('size', 'k')):
            p, = at[j]
            assert L[p] == f'movabs rax, {P[0][j]}', (nm, L[p])
            f.write(f'{nm} {p - BASE + 2} {P[0][j]}\n')
    print(f'SD2 {len(rows)} programs; each differs from the first one only in the fields size and k, at {min(at[0])} and {min(at[1])}')


if __name__ == '__main__':
    if sys.argv[1] == 'pairs':
        open(sys.argv[2], 'w').writelines(f'{a}\t{b}\n' for a, b in pairs())
        print('pairs', len(pairs()), 'inputs', len(inputs()))
    elif sys.argv[1] == 'sites':
        sites(*sys.argv[2:])
    else:
        sys.exit(main(*sys.argv[2:]))
