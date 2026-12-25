#!/usr/bin/env python3
"""mk_m2cv_red.py — STATUS-vir row 600 stage 0b (PREDICTIONS-M2-CV MC3): write the pinned red, attempts/GreenUnescM2CvMutD.lean.

It copies Brownfield/GreenUnescM2Cv.lean (the generated port) and replaces ONE line's right-hand side: `def mvRet : Code := <the
cap-var default>` gets GreenUnesc2.lean's `mRet` text (the movechk default), read from that file, never typed. Nothing else moves.
Refuses (rc 2) unless each needle occurs exactly once. Writes with mode 'x' (an existing output is refused).
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BF = os.path.join(os.path.dirname(HERE), 'Brownfield')
OUT = os.path.join(os.path.dirname(HERE), 'attempts', 'GreenUnescM2CvMutD.lean')


def one(pat, text, what):
    m = re.findall(pat, text, re.M)
    if len(m) != 1:
        print('mk_m2cv_red: REFUSED, %s found %d times' % (what, len(m)), file=sys.stderr)
        sys.exit(2)
    return m[0]


src = open(os.path.join(BF, 'GreenUnesc2.lean'), encoding='utf-8').read()
port = open(os.path.join(BF, 'GreenUnescM2Cv.lean'), encoding='utf-8').read()
old_rhs = one(r'^def mRet : Code := (.*)$', src, 'mRet')
cv_rhs = one(r'^def mvRet : Code := (.*)$', port, 'mvRet')
line_cv = 'def mvRet : Code := ' + cv_rhs
if port.count(line_cv) != 1:
    print('mk_m2cv_red: REFUSED, the mvRet line is not unique', file=sys.stderr)
    sys.exit(2)
mut = port.replace(line_cv, 'def mvRet : Code := ' + old_rhs)
with open(OUT, 'x', encoding='utf-8') as f:
    f.write(mut)
print('wrote attempts/GreenUnescM2CvMutD.lean (%d B; mvRet %d B -> %d B)' % (len(mut.encode('utf-8')), len(cv_rhs), len(old_rhs)))
