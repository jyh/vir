"""sudo_w_diff.py (row 818, PREDICTIONS-SUDO-W-DIFF): T's term for sudo set_cmnd's W twins against the native ASan binary's
table (object-SUDO/w.native.txt, written by object-SUDO/run_w_native.py), row by row, in two modes.

usage (from brownfield/): python3 -I tools/sudo_w_diff.py tools/llvm2s1.py   (rc 0 iff every run agrees)
Under T's --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, so the program T
reads is not byte-for-byte sudo's caller; the native side runs the same W twin on real pointers.
A row agrees when: NULL ↔ `pair (bool false) 0`; STR b ↔ `pair (bool true) 0` and the heap cells from 0 to the first 0 equal b;
ASAN … at o of an M-byte region ↔ `load index fault` in the region of that size (NewArgv: M = 8 × its cells, o / 8) at that
offset; T-ONLY ↔ `load index fault` at (s1, -1). The heap region is the size the sizing loop asks, Σ (strlen + 1) over the
arguments (heapcap's contract), 0 when a string has no NUL (such a row faults before the malloc).
"""
import importlib.util
import os
import re
import sys

BASE = {'NewArgv': 0, 's1': 100, 's2': 200, 'call': 300}
MODES = {'plain': {}, 'hardened': {'movechk_join': True, 'poison_join': True, 'movechk_formed': True}}
FILE = {'p2': 'unescape_fixed_w.O0.ll', 'p1': 'unescape_w.O0.ll'}


def strlen(b):
    return b.index(0) if 0 in b else None


def main():
    spec = importlib.util.spec_from_file_location('T', sys.argv[1])
    T = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(T)
    terms = {}
    for rel, f in FILE.items():
        src = open(os.path.join('object-SUDO', f)).read()
        for mode, kw in MODES.items():
            terms[rel, mode] = T.translate(src, layer=True, nodefault=True, capvar=True, heapcap=True, outtag=True, gepchain=True,
                                           intag=2, retheap=True, **kw)[0]
    rows = [l.split() for l in open(os.path.join('object-SUDO', 'w.native.txt')).read().splitlines() if l.strip()]
    agree = total = 0
    for r in rows:
        rel, s1h, s2h, avt, want = r[0], r[1], r[2], r[3], ' '.join(r[5:])
        s = {1: [int(x, 16) for x in s1h.split(',')], 2: [int(x, 16) for x in s2h.split(',')]}
        av = [int(t) for t in avt.split(',')]
        args_ = []
        for t in av[1:]:
            if t == 0:
                break
            args_.append(t)
        lens = [strlen(s[t]) if t in s else None for t in args_]
        size = 0 if any(n is None for n in lens) else sum(n + 1 for n in lens)
        H = dict([(BASE['NewArgv'] + j, t) for j, t in enumerate(av)] + [(BASE['s1'] + j, b) for j, b in enumerate(s[1])] +
                 [(BASE['s2'] + j, b) for j, b in enumerate(s[2])] + [(BASE['call'] + j, 171) for j in range(size)])
        R = {BASE['NewArgv']: len(av), BASE['s1']: len(s[1]), BASE['s2']: len(s[2]), BASE['call']: size}
        for mode in MODES:
            res = T.interp(terms[rel, mode], {'NewArgv': ('cap', BASE['NewArgv']), 's1': ('cap', BASE['s1']),
                                               's2': ('cap', BASE['s2']), 'call': ('cap', BASE['call'])}, {'H': H, 'R': R})
            total += 1
            if res[0] == 'fuel':
                got, ok = 'FUEL', False
            elif res[0] == 'done':
                v, Hs = res[1], res[3]['H']
                if v == ('pair', ('bool', False), ('int', 0)):
                    got = 'NULL'
                elif v[0] == 'pair' and v[1] == ('bool', True) and v[2] == ('int', 0):
                    bs, j = [], 0
                    while True:
                        c = Hs.get(BASE['call'] + j)
                        bs.append(c)
                        if c in (0, None):
                            break
                        j += 1
                    got = 'STR ' + ','.join('%02x' % c if c is not None else '??' for c in bs)
                else:
                    got = 'RET %r' % (v,)
                ok = got == want
            else:
                m = re.match(r'load index fault p=(\d+) i=(-?\d+)', res[1])
                got = res[1]
                if want == 'T-ONLY':
                    ok = bool(m) and int(m.group(1)) == BASE['s1'] and int(m.group(2)) == -1
                else:
                    w = re.match(r'ASAN:\S+ READ at (\d+) of a (\d+)-byte region$', want)
                    ok = False
                    if m and w:
                        p, i, o, M = int(m.group(1)), int(m.group(2)), int(w.group(1)), int(w.group(2))
                        if p == BASE['NewArgv']:
                            ok = M == 8 * len(av) and i == o // 8
                        elif p in (BASE['s1'], BASE['s2']):
                            ok = M == R[p] and i == o
            agree += ok
            print('%s %s %-8s %s | native %s | T %s' % ('AGREE ' if ok else 'DIFFER', rel, mode, ' '.join(r[1:4]), want, got))
    print('sudo_w_diff: rows %d, runs %d, agree %d, differ %d' % (len(rows), total, agree, total - agree))
    return 0 if agree == total else 1


if __name__ == '__main__':
    sys.exit(main())
