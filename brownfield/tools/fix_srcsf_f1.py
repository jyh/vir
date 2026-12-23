#!/usr/bin/env python3
"""fix_srcsf_f1.py — STATUS-vir row 596 stage 3, fix F1 (PREDICTIONS-SUMCOPY-SRC), named from bf-318's measurement.

bf-318: y4R's addNsw step (`exact addNswByte` against the zext operand that `srcR_mop rfl rfl` computed) reaches KERNEL deep
recursion at 400k, 2M and 20M alike; e17 (the same two steps: zext by `zextByte` into `ofInt 32 b.toNat`, then TLOps' `addNsw32` on
two `ofInt 32` operands) passes at the DEFAULT limit. F1 puts e17's text into y4R, spliced from attempts/SrcSfB4Probe2.lean (never
retyped), and replaces the now-unused `addNswByte` with the probe's `zextByte`. Counted replacements; refuses on any miss.
usage: python3 -I tools/fix_srcsf_f1.py      (edits Brownfield/S2B/SrcSf.lean in place; prints the counts)
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcSf.lean')
PROBE = os.path.join(ROOT, 'attempts', 'SrcSfB4Probe2.lean')


def block(text, start, stop):
    i = text.index(start)
    j = text.index(stop, i)
    return text[i:j]


def main():
    src = open(SRC, encoding='utf-8').read()
    probe = open(PROBE, encoding='utf-8').read()
    # (1) the helper: addNswByte (docstring through its proof) -> the probe's zextByte (docstring through its proof)
    old_helper = block(src, '/-- `add nsw i32` of a running sum', '\nsection')
    zneedle = "/-- `zext i8 → i32` of ANY byte, in TLOps' `ofInt 32` form"
    if probe.count(zneedle) != 1:
        raise SystemExit('REFUSED: the zextByte docstring occurs %d times in the probe' % probe.count(zneedle))
    new_helper = block(probe, zneedle, '\nsection')
    if 'theorem zextByte' not in new_helper or new_helper.count('theorem ') != 1:
        raise SystemExit('REFUSED: the zextByte block is not exactly one theorem')
    if src.count(old_helper) != 1:
        raise SystemExit('REFUSED: addNswByte block occurs %d times' % src.count(old_helper))
    # (2) y4R's walk: from `vrunRS FatF_subst` through the addNsw bullet -> e17's walk from `vnorm FatF_subst` through its addNsw
    y4 = src.index('theorem y4R ')
    a = src.index('  vrunRS FatF_subst\n', y4)
    b = src.index('    exact addNswByte (BitVec.ofInt 8 n2) hs0 hs1\n', a) + len('    exact addNswByte (BitVec.ofInt 8 n2) hs0 hs1\n')
    e17 = probe.index('theorem e17 ')
    pa = probe.index('  vnorm FatF_subst\n', e17)
    pb = probe.index('  all_goals sorry\n', pa)
    new_walk = probe[pa:pb]
    if new_walk.count('(vstepRS; try vnorm FatF_subst)') != 15:
        raise SystemExit('REFUSED: e17 does not carry 15 automatic steps')
    out = src[:a] + new_walk + src[b:]
    out = out.replace(old_helper, new_helper, 1)
    pr_old, pr_new = '#print axioms Brownfield.SRCF.addNswByte\n', '#print axioms Brownfield.SRCF.zextByte\n'
    if out.count(pr_old) != 1:
        raise SystemExit('REFUSED: the addNswByte print line occurs %d times' % out.count(pr_old))
    out = out.replace(pr_old, pr_new, 1)
    if 'addNswByte' in out:
        raise SystemExit('REFUSED: addNswByte still named after the splice')
    open(SRC, 'w', encoding='utf-8').write(out)
    print('F1: helper replaced (1); y4R walk replaced (1): %d -> %d chars; 15 automatic steps, zextByte, addNsw32' % (
        b - a, len(new_walk)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
