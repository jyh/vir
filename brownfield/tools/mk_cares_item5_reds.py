#!/usr/bin/env python3
"""mk_cares_item5_reds.py — STATUS-vir row 709 step 5 (PREDICTIONS-CARES-ITEM5 IT6): the two reds, each a copy into attempts/
with ONE line replaced (a once-only replacement; refuses, rc 2, unless the anchor occurs exactly once and the line count is kept).
Line numbers are preserved, so a red's site is read against the green file's lines.
  R1 attempts/CaresItem5RedBound.lean : GreenCaresP1V1 with c8V's `C < 2 ^ 31` loosened to `C < 2 ^ 31 + 1` (block 14's fit
                                        can no longer be shown).
  R2 attempts/CaresItem5RedSpec.lean  : GreenCaresP1V2 with cares_p1_value's return read as `retC (encW s)` (D4 dropped), and
                                        then GreenCaresItem5's `cares_item5` cut by declaration and appended unchanged (it needs
                                        p2's post, so it must red too).
The predicted sites are pinned in attempts/CARES-ITEM5-REDS.md before either red is built.
usage: python3 -I tools/mk_cares_item5_reds.py   (writes both files, opened 'x': refuses to overwrite)"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
sys.path.insert(0, here)
from mk_cares_p1 import item, lines_of  # noqa: E402

V1 = os.path.join(root, 'Brownfield', 'GreenCaresP1V1.lean')
V2 = os.path.join(root, 'Brownfield', 'GreenCaresP1V2.lean')
I5 = os.path.join(root, 'Brownfield', 'GreenCaresItem5.lean')


def once(s, old, new, what):
    n = s.count(old)
    if n != 1 or old.count('\n') != new.count('\n'):
        print('mk_cares_item5_reds: REFUSED, %s: the anchor occurs %d times (or the line count moves)' % (what, n), file=sys.stderr)
        sys.exit(2)
    return s.replace(old, new)


def main():
    v1 = open(V1, encoding='utf-8').read()
    r1 = once(v1, '    (hC31 : C < 2 ^ 31)\n', '    (hC31 : C < 2 ^ 31 + 1)\n', 'R1')
    v2 = open(V2, encoding='utf-8').read()
    r2 = once(v2, '      (PostV name q0 Ln Lq fn (bv32 (retC (enc (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq)) := by\n'
                  '  have H := v0V',
              '      (PostV name q0 Ln Lq fn (bv32 (retC (encW (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq)) := by\n'
              '  have H := v0V', 'R2')
    i5 = item(lines_of(I5), 'theorem cares_item5 ')
    tail = '\n#print axioms Brownfield.CP.cares_p1_value\n'
    if not r2.endswith(tail):
        print('mk_cares_item5_reds: REFUSED, R2: GreenCaresP1V2 does not end as expected', file=sys.stderr)
        return 2
    r2 = r2[:-len(tail)] + tail + '\nnamespace Brownfield.CP\nopen VIRC VIRL1 VIRL2\nopen Brownfield.SL (NoZ)\n' \
        'open Brownfield.SU (PostV bsR put)\nopen Brownfield.CS (bv32 retC enc)\n\n' + i5 + '\n\nend Brownfield.CP\n'
    for name, txt in (('CaresItem5RedBound.lean', r1), ('CaresItem5RedSpec.lean', r2)):
        with open(os.path.join(root, 'attempts', name), 'x', encoding='utf-8') as fh:
            fh.write(txt)
        print('wrote attempts/%s (%d lines)' % (name, txt.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
