#!/usr/bin/env python3
"""check_b1j_twins.py — STATUS-vir row 768 (PREDICTIONS-SUDO-B1-J BJ3): each hardened B1 claim has EXACTLY its plain twin's explicit
binders (name and type, whitespace-normalised) plus ONE `hbyte`, LAST. tools/check_a1j_twins.py's `check` (loaded by path), with
B1's pairs; no second parser.

usage: python3 -I tools/check_b1j_twins.py [FILE]   (run from brownfield/; FILE defaults to Brownfield/GreenUnescD6B1J.lean)
       python3 -I tools/check_b1j_twins.py --selftest [FILE]   (a planted extra binder and a dropped hbyte must each FAIL)
rc 0 iff every pair holds (or, with --selftest, iff the green holds and both plants fail)."""
import importlib.util
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('check_a1j_twins', os.path.join(here, 'check_a1j_twins.py'))
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

PLAIN = 'Brownfield/GreenUnescD6B1V.lean'
PAIRS = [('unesc_packed_b1_value', 'unesc_packed_b1_cvj_value'), ('unesc_versions_b1', 'unesc_versions_b1_j')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255) :'


def run(hard, plain):
    return [(pn, hn) + C.check(plain, pn, hard, hn) for pn, hn in PAIRS]


def main(argv):
    rest = [a for a in argv[1:] if a != '--selftest']
    f = rest[0] if rest else 'Brownfield/GreenUnescD6B1J.lean'
    hard, plain = open(f, encoding='utf-8').read(), open(PLAIN, encoding='utf-8').read()
    if '--selftest' in argv:
        green = all(r[2] for r in run(hard, plain))
        m1 = hard.replace('    (hseg : Seg fr Lf ff 0 zs)\n', '    (hseg : Seg fr Lf ff 0 zs) (hX : True)\n', 1)
        i = hard.index('theorem unesc_packed_b1_cvj_value ')   # the plant goes in THE CLAIM (d1V's binder line ends the same way)
        m2 = hard[:i] + hard[i:].replace(' ' + HB, ' :', 1)
        r1, r2 = run(m1, plain)[0][2], run(m2, plain)[0][2]
        planted = m1 != hard and m2 != hard
        print('check_b1j_twins --selftest: green %s; planted-extra FAILS %s; dropped-hbyte FAILS %s; plants applied %s' %
              (green, not r1, not r2, planted))
        return 0 if (green and planted and not r1 and not r2) else 1
    res = run(hard, plain)
    for pn, hn, ok, why in res:
        print('  %s %s vs %s: %s' % ('HOLDS' if ok else 'FAILS', hn, pn, why))
    n = sum(1 for r in res if r[2])
    print('check_b1j_twins: %d/%d' % (n, len(res)))
    return 0 if n == len(res) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
