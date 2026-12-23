#!/usr/bin/env python3
"""sudo_value_check_wide.py — row 549: row 546's claim (unesc_fixed_value) against T's interpreter on a SECOND AXIS, the cell
values. The first check (sudo_value_check.py) used 7 symbols, none >= 128. Here every cell value 0..255 appears, plus four cells
outside 0..255 that the term reads by `ofInt 8` (348 and -164 read as 92, a backslash; 256 and -256 read as 0, a zero).
The claim is evaluated in the TERM's reading: byte = cell mod 256 (ofInt 8 then toNat), stored as that byte (toIntU 8).

usage: sudo_value_check_wide.py PATH_TO_llvm2s1.py
Population: (a) every from of 2 cells over S (S = 0..255 plus the four) whose reading holds a zero; (b) every from
[e, c, z] with e in {92, 348}, c in S, z in {0, 256, -256, 65} whose reading holds a zero. Every Lu in 1..3, every D in 0..Lu.
user_args starts as 200 + j. Prints runs, matches, mismatches (first 5), each spec mutant's mismatch count (POSITIVE CONTROLS,
each must be > 0), and the population counts. In-process cap: exits 7 if RSS passes 2048 MB (checked every 2,000 runs).
Exit 0 iff every run matches and every mutant is caught.
"""
import importlib.util
import os
import resource
import sys

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object-SUDO')
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)

CAP_MB = int(os.environ.get('CHECK_CAP_MB', '2048'))
S = list(range(256)) + [348, -164, 256, -256]


def rss_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / (1024 * 1024) if sys.platform == 'darwin' else r / 1024


def rd(c):
    return c % 256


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
    r = [rd(c) for c in fb]
    L = r.index(0)
    out = unesc(r[:L], drop=(mut != 'nodrop'))
    U = len(out)
    if (d <= U + 1) if mut == 'nullplus1' else (d <= U):
        ua, flag = out[:d], False
    else:
        ua, flag = out + [0], True
    return flag, ua + fu[len(ua):], list(fb)


def froms():
    for a in S:
        for b in S:
            if rd(a) == 0 or rd(b) == 0:
                yield [a, b]
    for e in (92, 348):
        for c in S:
            for z in (0, 256, -256, 65):
                fb = [e, c, z]
                if any(rd(x) == 0 for x in fb):
                    yield fb


def main():
    if os.environ.get('CHECK_PLANT_CAP') == '1':
        global CAP_MB
        CAP_MB = 0          # the plant: the cap must bind at the first check
    prog = T.translate(open(os.path.join(obj, 'unescape_one_fixed.O0.ll')).read(), poison=False, layer=True, nodefault=True,
                       movechk=True)[0]
    runs = match = nfrom = 0
    bad = []
    mut_bad = {'nodrop': 0, 'nullplus1': 0}
    for fb in froms():
        nfrom += 1
        lf = len(fb)
        for lu in range(1, 4):
            fu = [200 + j for j in range(lu)]
            for d in range(0, lu + 1):
                H = {j: fb[j] for j in range(lf)}
                H.update({lf + j: fu[j] for j in range(lu)})
                r = T.interp(prog, {'user_args': ('cap', lf), 'size': d, 'from': ('cap', 0)}, {'H': H, 'R': {0: lf, lf: lu}})
                runs += 1
                if runs % 2000 == 1 and rss_mb() > CAP_MB:
                    print('CAP: RSS %.0f MB > %d MB at run %d; aborting' % (rss_mb(), CAP_MB, runs))
                    return 7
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
    print('froms=%d runs=%d match=%d mismatch=%d maxrss_mb=%.0f' % (nfrom, runs, match, len(bad), rss_mb()))
    for b in bad[:5]:
        print('MISMATCH', b)
    for m, c in sorted(mut_bad.items()):
        print('positive control (spec mutant %s): %d mismatches%s' % (m, c, '' if c else '  <- BLIND'))
    return 0 if not bad and all(mut_bad.values()) else 1


if __name__ == '__main__':
    sys.exit(main())
