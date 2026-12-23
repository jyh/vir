#!/usr/bin/env python3
"""mk_item5_reds.py — STATUS-vir row 704 step 2 (PREDICTIONS-SUDO-ITEM5-LEAN IL6): the two reds of Brownfield/GreenUnescD6P1V.lean,
each a whole copy into attempts/ with ONE line replaced (a once-only replacement; refuses, rc 2, unless the anchor occurs exactly
once). Line numbers are preserved, so a red's site is read against the green file's lines.
  R1 attempts/Item5RedDomain.lean  hitsBug's last-byte clause made false     -> predicted 1 error, line 204
  R2 attempts/Item5RedSpec.lean    IL1's post without the NUL (put ua S fu)  -> predicted 2 errors, lines 334 and 347
usage: mk_item5_reds.py            (writes both files, opened 'x': refuses to overwrite)"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
SRC = os.path.join(root, 'Brownfield', 'GreenUnescD6P1V.lean')
REDS = [
    ('Item5RedDomain.lean', '  | [b] => b == 92\n', '  | [b] => false\n'),
    ('Item5RedSpec.lean',
     '      (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) := by\n  rw [eUnescPackedP1_eq]\n',
     '      (PostV fr ua Lf Lu ff vT (put ua (joinS fr ff 0 zs) fu)) := by\n  rw [eUnescPackedP1_eq]\n'),
]


def main():
    s = open(SRC, encoding='utf-8').read()
    for name, old, new in REDS:
        n = s.count(old)
        if n != 1:
            print('mk_item5_reds: REFUSED, the anchor for %s occurs %d times' % (name, n), file=sys.stderr)
            return 2
        assert old.count('\n') == new.count('\n')
        out = os.path.join(root, 'attempts', name)
        with open(out, 'x', encoding='utf-8') as fh:
            fh.write(s.replace(old, new))
        print('wrote attempts/%s (one replacement, %d line(s))' % (name, old.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
