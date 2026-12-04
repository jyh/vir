#!/usr/bin/env python3
"""mk_cares_size_reds.py — STATUS-vir row 709 step 6 S6a (PREDICTIONS-CARES-SIZE-VALUE SZ5): the two reds of
Brownfield/GreenCaresSizeV.lean, each a whole copy into attempts/ with ONE line replaced (once-only; refuses, rc 2, unless the
anchor occurs exactly once and the line count is kept). Line numbers are preserved.
  R1 attempts/CaresSizeRedRange.lean : block 1's toIntS step proved WITHOUT z < 2^63 (`(by omega)` only)
  R2 attempts/CaresSizeRedValue.lean : the claim's result `z + 2` read as `z + 1`
The predicted sites are pinned in attempts/CARES-SIZE-REDS.md before either red is built.
usage: python3 -I tools/mk_cares_size_reds.py   (writes both files, opened 'x')"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
SRC = os.path.join(root, 'Brownfield', 'GreenCaresSizeV.lean')
REDS = [
    ('CaresSizeRedRange.lean', '(by have h63 : z < 9223372036854775808 := hz63; omega)', '(by omega)'),
    ('CaresSizeRedValue.lean',
     '    Triple (RegionAt name Ln fn) (eSize name) (PostZ name Ln fn (BitVec.ofInt 64 (z + 2))) := by\n',
     '    Triple (RegionAt name Ln fn) (eSize name) (PostZ name Ln fn (BitVec.ofInt 64 (z + 1))) := by\n'),
]


def main():
    s = open(SRC, encoding='utf-8').read()
    for name, old, new in REDS:
        n = s.count(old)
        if n != 1 or old.count('\n') != new.count('\n'):
            print('mk_cares_size_reds: REFUSED, the anchor for %s occurs %d times' % (name, n), file=sys.stderr)
            return 2
        with open(os.path.join(root, 'attempts', name), 'x', encoding='utf-8') as fh:
            fh.write(s.replace(old, new))
        print('wrote attempts/%s' % name)
    return 0


if __name__ == '__main__':
    sys.exit(main())
