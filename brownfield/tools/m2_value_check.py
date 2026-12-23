#!/usr/bin/env python3
"""m2_value_check.py — row 607 (PRICE-M2-VALUE), a check run BEFORE any proof: does the price's claim describe every run of m2's
term (unescape_one_m2: the fixed loop with BOTH room checks removed) in T's reference interpreter? Not a proof: T's interpreter is
T's own, and the population is finite. sudo_value_check.py's population and flags (--layer --no-default --movechk), re-aimed.

usage: m2_value_check.py PATH_TO_llvm2s1.py
Population: every from of 1..4 bytes over ALPHA that holds a zero (bytes after the first zero included), every Lu in 1..5, every
size D in 0..Lu+1 (m2 never reads size, so D must not matter). user_args starts as 200 + j (fu).
- IN the caller's sizing (L + 1 <= Lu, L the least zero; hzc at its least witness): the claim is (flag true, user_args =
  unesc(bs) ++ [0] then fu, from unchanged), every D alike.
- OUTSIDE it: each run's outcome is counted (done / not done), and a done run is judged by the same claim. This measures whether
  hzc is NECESSARY, never asserts it.
Positive controls, spec mutants over the IN population (each must be > 0, or the check is blind to it): 'nodrop' (keep every
backslash) and 'nonul' (no trailing NUL: user_args = unesc(bs) then fu).
Exit 0 iff the claim matches every IN run and every mutant is caught.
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


def claim(fb, fu, mut=None):
    L = fb.index(0)
    out = unesc(fb[:L], drop=(mut != 'nodrop'))
    ua = out if mut == 'nonul' else out + [0]
    return True, ua + fu[len(ua):], list(fb)


def main():
    prog = T.translate(open(os.path.join(obj, 'unescape_one_m2.O0.ll')).read(), poison=False, layer=True, nodefault=True,
                       movechk=True)[0]
    runs_in = match = runs_out = out_done = out_notdone = out_done_match = 0
    out_notdone_U = {'U < Lu': 0, 'U >= Lu': 0}
    out_done_U = {'U < Lu': 0, 'U >= Lu': 0}
    bad = []
    mut_bad = {'nodrop': 0, 'nonul': 0}
    for n in range(1, 5):
        for fb in itertools.product(ALPHA, repeat=n):
            fb = list(fb)
            if 0 not in fb:
                continue
            lf, L = len(fb), fb.index(0)
            U = len(unesc(fb[:L]))
            for lu in range(1, 6):
                fu = [200 + j for j in range(lu)]
                for d in range(0, lu + 2):
                    H = {j: fb[j] for j in range(lf)}
                    H.update({lf + j: fu[j] for j in range(lu)})
                    r = T.interp(prog, {'user_args': ('cap', lf), 'size': d, 'from': ('cap', 0)}, {'H': H, 'R': {0: lf, lf: lu}})
                    inside = L + 1 <= lu
                    key = 'U < Lu' if U < lu else 'U >= Lu'
                    got = None
                    if r[0] == 'done':
                        v, st = r[1], r[3]
                        got = (v == ('pair', ('bool', True), ('int', 0)), [st['H'][lf + j] for j in range(lu)],
                               [st['H'][j] for j in range(lf)])
                    if inside:
                        runs_in += 1
                        if got is not None and got == claim(fb, fu):
                            match += 1
                        else:
                            bad.append((fb, lu, d, r[0], got, claim(fb, fu)))
                        for m in mut_bad:
                            if got != claim(fb, fu, mut=m):
                                mut_bad[m] += 1
                    else:
                        runs_out += 1
                        if got is None:
                            out_notdone += 1
                            out_notdone_U[key] += 1
                        else:
                            out_done += 1
                            out_done_U[key] += 1
                            out_done_match += got == claim(fb, fu)
    print('IN  (L + 1 <= Lu): runs=%d match=%d mismatch=%d' % (runs_in, match, len(bad)))
    for b in bad[:5]:
        print('MISMATCH', b)
    print('OUT (L + 1 > Lu):  runs=%d done=%d (claim matches %d) not-done=%d' % (runs_out, out_done, out_done_match, out_notdone))
    print('OUT by the unescaped length U: not-done %s; done %s' % (out_notdone_U, out_done_U))
    for m, c in sorted(mut_bad.items()):
        print('positive control (spec mutant %s): %d mismatches%s' % (m, c, '' if c else '  <- BLIND'))
    return 0 if not bad and all(mut_bad.values()) else 1


if __name__ == '__main__':
    sys.exit(main())
