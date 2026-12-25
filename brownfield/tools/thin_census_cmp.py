#!/usr/bin/env python3
"""thin_census_cmp.py — STATUS-vir row 578, PREDICTIONS-S2B-THIN TH1: join the generator's classification with Lean's.

usage: python3 -I tools/thin_census_cmp.py PLAN LOG
  PLAN: the output of `python3 -I tools/mk_s2b_thin.py --plan --all` (its `ALL <file> <kind> <full> <0|1>` lines)
  LOG:  a build log of attempts/ThinCensus.lean (its `LEAN dep|ind <name>` lines and one LEANCOUNT line)
For each of the generator's declarations, `VIRC.<full>` must be a constant Lean printed (else MISSING: the generator's name
derivation is wrong). Prints MISSING, AGREE, GEN-ONLY (kept by text, independent by Lean) and LEAN-ONLY (dependent by Lean, not
kept), each name listed. rc 0 iff MISSING = GEN-ONLY = LEAN-ONLY = 0; rc 1 otherwise; rc 2 on an unreadable input.
"""
import sys


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    gen = {}
    for ln in open(sys.argv[1], encoding='utf-8'):
        p = ln.split()
        if len(p) == 5 and p[0] == 'ALL':
            gen['VIRC.' + p[3]] = p[4] == '1'
    lean, counts = {}, None
    for ln in open(sys.argv[2], encoding='utf-8', errors='replace'):
        p = ln.split()
        if len(p) == 3 and p[0] == 'LEAN' and p[1] in ('dep', 'ind'):
            lean[p[2]] = p[1] == 'dep'
        elif p[:1] == ['LEANCOUNT']:
            counts = ln.strip()
    if not gen or not lean or counts is None:
        print('UNREADABLE: gen=%d lean=%d countline=%s' % (len(gen), len(lean), counts is not None))
        return 2
    missing = sorted(n for n in gen if n not in lean)
    agree = sorted(n for n in gen if n in lean and gen[n] == lean[n])
    gen_only = sorted(n for n in gen if n in lean and gen[n] and not lean[n])
    lean_only = sorted(n for n in gen if n in lean and lean[n] and not gen[n])
    print(counts)
    print('generator decls=%d kept=%d; Lean constants=%d dependent=%d' % (len(gen), sum(gen.values()), len(lean), sum(lean.values())))
    print('Lean-dependent among the generator decls: %d' % sum(1 for n in gen if lean.get(n)))
    for tag, xs in (('MISSING', missing), ('GEN-ONLY', gen_only), ('LEAN-ONLY', lean_only)):
        print('%s %d' % (tag, len(xs)))
        for x in xs:
            print('    %s %s' % (tag, x))
    print('AGREE %d of %d' % (len(agree), len(gen)))
    return 0 if not (missing or gen_only or lean_only) else 1


if __name__ == '__main__':
    sys.exit(main())
