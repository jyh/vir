#!/usr/bin/env python3
"""sudo_value_check.py — row 546 (PRICE-SUDO-VALUE), a check run BEFORE any proof: does the price's claim describe every run of
p2's term in T's reference interpreter? Not a proof: T's interpreter is T's own, and the population is finite.

usage: sudo_value_check.py PATH_TO_llvm2s1.py
Population: every from of 1..4 bytes over the alphabet ALPHA that holds a zero (bytes after the first zero included, as W2's), every
Lu in 1..5, every size D in 0..Lu (stage 1's hsz: D <= Lu). user_args starts as 200 + j (fu, distinguishable from any output byte).
For each run: the claim's (flag, user_args, from) against the interpreter's final store. Prints runs, matches, mismatches (the
first 5), and the mismatch count of each planted spec mutant (POSITIVE CONTROLS: each must be > 0, or the check is blind to it).
Exit 0 iff the claim matches every run and every mutant is caught.
"""
import importlib.util
import itertools
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object-SUDO')
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)

ALPHA = [97, 92, 32, 9, 13, 14, 0]   # a, backslash, space, the ends of 9..13, 14 (just outside), NUL


def is_sp(c):
    return c == 32 or 9 <= c <= 13


def unesc(bs, drop=True):
    out, i = [], 0
    while i < len(bs):
        if drop and bs[i] == 92 and i + 1 < len(bs) and not is_sp(bs[i + 1]):
            out.append(bs[i + 1])
            i += 2
        else:
            out.append(bs[i])
            i += 1
    return out


def claim(fb, lu, d, fu, mut=None):
    L = fb.index(0)
    out = unesc(fb[:L], drop=(mut != 'nodrop'))
    U = len(out)
    null_cond = (d <= U + 1) if mut == 'nullplus1' else (d <= U)
    if not null_cond:
        ua = out + [0]
        flag = True
    else:
        ua = out[:d]
        flag = False
    return flag, ua + fu[len(ua):], list(fb)


def main():
    prog = T.translate(open(os.path.join(obj, 'unescape_one_fixed.O0.ll')).read(), poison=False, layer=True, nodefault=True,
                       movechk=True)[0]
    runs = match = 0
    bad = []
    mut_bad = {'nodrop': 0, 'nullplus1': 0}
    for n in range(1, 5):
        for fb in itertools.product(ALPHA, repeat=n):
            fb = list(fb)
            if 0 not in fb:
                continue
            lf = len(fb)
            for lu in range(1, 6):
                fu = [200 + j for j in range(lu)]
                for d in range(0, lu + 1):
                    H = {j: fb[j] for j in range(lf)}
                    H.update({lf + j: fu[j] for j in range(lu)})
                    r = T.interp(prog, {'user_args': ('cap', lf), 'size': d, 'from': ('cap', 0)}, {'H': H, 'R': {0: lf, lf: lu}})
                    runs += 1
                    if r[0] != 'done':
                        bad.append((fb, lu, d, 'not done', r[:2]))
                        continue
                    v, st = r[1], r[3]
                    got_flag = v == ('pair', ('bool', True), ('int', 0))
                    if not got_flag and v != ('pair', ('bool', False), ('int', 0)):
                        bad.append((fb, lu, d, 'value', v))
                        continue
                    got = (got_flag, [st['H'][lf + j] for j in range(lu)], [st['H'][j] for j in range(lf)])
                    if got == claim(fb, lu, d, fu):
                        match += 1
                    else:
                        bad.append((fb, lu, d, 'claim', got, claim(fb, lu, d, fu)))
                    for m in mut_bad:
                        if got != claim(fb, lu, d, fu, mut=m):
                            mut_bad[m] += 1
    print('runs=%d match=%d mismatch=%d' % (runs, match, len(bad)))
    for b in bad[:5]:
        print('MISMATCH', b)
    for m, c in sorted(mut_bad.items()):
        print('positive control (spec mutant %s): %d mismatches%s' % (m, c, '' if c else '  <- BLIND'))
    return 0 if not bad and all(mut_bad.values()) else 1


if __name__ == '__main__':
    sys.exit(main())
