#!/usr/bin/env python3
"""mk_crc32mc_reds.py — STATUS-vir row 561 (PREDICTIONS-CRC32-MC CM5): write the probed safety proof's red, never by hand.

usage: python3 -I tools/mk_crc32mc_reds.py      (run from brownfield/)
attempts/Crc32MCMutB.lean = Brownfield/GreenCrc32MC.lean with crc32_mcj_safe's hlen weakened to `≤ Lb + 1` (buf's region one cell
short of len), its namespace renamed CMB so it can sit beside the original. Every other line is GreenCrc32MC's, byte for byte.
Prints the line it pins: ONE error, at the omega that discharges m0's `len ≤ Lb`. The output must not exist (opened 'x').
"""
import sys


def main():
    src = open('Brownfield/GreenCrc32MC.lean').read()
    old = '(hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) :\n    Triple (RegionAt b Lb fb ∗ RegionAt g 256 fg) (eCrcM crc b len g)'
    if src.count(old) != 1:
        raise SystemExit('the hlen statement is not unique')
    out = src.replace(old, old.replace('≤ Lb)', '≤ Lb + 1)'))
    out = out.replace('namespace Brownfield.CM\n', 'namespace Brownfield.CMB\n').replace('end Brownfield.CM\n', 'end Brownfield.CMB\n')
    out = out.replace('#print axioms Brownfield.CM.', '#print axioms Brownfield.CMB.')
    with open('attempts/Crc32MCMutB.lean', 'x') as f:
        f.write(out)
    lines = out.split('\n')
    pin = [i + 1 for i, s in enumerate(lines) if s.startswith('  exact jM (m0 b g Lb fb fg ((BitVec.ofInt 64 len).toNat) (by omega)')]
    if len(pin) != 1:
        raise SystemExit('the m0 line found %d times' % len(pin))
    print('wrote attempts/Crc32MCMutB.lean: hlen <= Lb + 1; ONE error pinned at :%d (the omega for m0\'s len <= Lb)' % pin[0])
    return 0


if __name__ == '__main__':
    sys.exit(main())
