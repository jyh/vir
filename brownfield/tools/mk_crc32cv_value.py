#!/usr/bin/env python3
"""mk_crc32cv_value.py — STATUS-vir row 567 (PREDICTIONS-CRC32-CV-VALUE CW2): write GreenCrc32CvV.lean's block section, never by hand.

usage: python3 -I tools/mk_crc32cv_value.py      (run from brownfield/)
Takes GreenCrc32V.lean's `section … end` (the six value block lemmas v9 v8 v6 v4 v3 v0, row 556) and applies exactly these renames,
each on word boundaries: FatC_subst→FatCv_subst, TCV→TCVv, goC→goCv, goRC→goRCv, jC→jCv, v<digit>→u<digit>. Then it replaces the one
line `-- @@BLOCKS@@` in Brownfield/GreenCrc32CvV.lean with the result. It refuses unless the section is found once, holds six
theorems, every rename fires, and the marker occurs once. Prints each rename's count.
"""
import re
import sys

RENAMES = [(r'\bFatC_subst\b', 'FatCv_subst'), (r'\bTCV\b', 'TCVv'), (r'\bgoC\b', 'goCv'), (r'\bgoRC\b', 'goRCv'),
           (r'\bjC\b', 'jCv'), (r'\bv([0-9])\b', r'u\1')]


def main():
    src = open('Brownfield/GreenCrc32V.lean', encoding='utf-8').read()
    m = re.search(r'^section\n.*?^end\n', src, re.M | re.S)
    if not m or src.count('\nsection\n') != 1:
        raise SystemExit('the section is not found exactly once')
    blk = m.group(0)
    if len(re.findall(r'^theorem v[0-9] ', blk, re.M)) != 6:
        raise SystemExit('the section does not hold six theorems')
    for pat, rep in RENAMES:
        blk, n = re.subn(pat, rep, blk)
        if n == 0:
            raise SystemExit('rename %s fired 0 times' % pat)
        print('%-16s %3d' % (pat, n))
    dst = 'Brownfield/GreenCrc32CvV.lean'
    out = open(dst, encoding='utf-8').read()
    marker = '-- @@BLOCKS@@\n'
    if out.count(marker) != 1:
        raise SystemExit('the marker occurs %d times' % out.count(marker))
    open(dst, 'w', encoding='utf-8').write(out.replace(marker, blk))
    print('wrote %d lines into %s' % (blk.count('\n'), dst))
    return 0


if __name__ == '__main__':
    sys.exit(main())
