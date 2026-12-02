#!/usr/bin/env python3
"""mk_crc32cv_reds.py — STATUS-vir row 565 (PREDICTIONS-CRC32-CV CC4): write the cap-var safety proof's red, never by hand.

usage: python3 -I tools/mk_crc32cv_reds.py      (run from brownfield/)
attempts/Crc32CvMutB.lean = Brownfield/GreenCrc32Cv.lean with crc32_cv_safe's hlen weakened to `≤ Lb + 1` (buf's region one cell
short of len), its namespace renamed CVSB so it can sit beside the original. Every other line is GreenCrc32Cv's, byte for byte.
Prints the line it pins: ONE error, at the omega that discharges v0's `len ≤ Lb`. The output must not exist (opened 'x').
"""
import sys


def main():
    src = open('Brownfield/GreenCrc32Cv.lean').read()
    old = "(hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) :\n    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCv' crc b len g)"
    if src.count(old) != 1:
        raise SystemExit('the hlen statement is not unique')
    out = src.replace(old, old.replace('≤ Lb)', '≤ Lb + 1)'))
    for a, b in (('namespace Brownfield.CVS\n', 'namespace Brownfield.CVSB\n'), ('end Brownfield.CVS\n', 'end Brownfield.CVSB\n')):
        if out.count(a) != 1:
            raise SystemExit('%r found %d times' % (a, out.count(a)))
        out = out.replace(a, b)
    out = out.replace('#print axioms Brownfield.CVS.', '#print axioms Brownfield.CVSB.')
    with open('attempts/Crc32CvMutB.lean', 'x') as f:
        f.write(out)
    lines = out.split('\n')
    pin = [i + 1 for i, s in enumerate(lines) if s.startswith('  exact jCv (v0 b g Lb fb fg ((BitVec.ofInt 64 len).toNat) (by omega)')]
    if len(pin) != 1:
        raise SystemExit('the v0 line found %d times' % len(pin))
    print("wrote attempts/Crc32CvMutB.lean: hlen <= Lb + 1; ONE error pinned at :%d (the omega for v0's len <= Lb)" % pin[0])
    return 0


if __name__ == '__main__':
    sys.exit(main())
