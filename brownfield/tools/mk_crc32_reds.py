#!/usr/bin/env python3
"""mk_crc32_reds.py — row 555 (PREDICTIONS-CRC32-TRIPLE CS5): write the two mutants of Brownfield/GreenCrc32.lean into attempts/.
Each changed line is named by its number and its old text (refused if the old text is not there); an output file that exists is
refused.
usage: mk_crc32_reds.py
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(here, '..', 'Brownfield', 'GreenCrc32.lean')
OLD36 = 'def PostC (b t : Int) (Lb : Nat) (fb ft : Int → Int) : Atom₂ → Assn := fun _ => RegionAt b Lb fb ∗ RegionAt t 256 ft'
OLD40 = '  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatC (sC k c l rv ca la o b t)) (PostC b t Lb fb ft)'
OLD145 = ('theorem crc32_v1_safe (crc len b t : Int) (Lb : Nat) (fb ft : Int → Int) '
          '(hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) :')
MUTANTS = {
    # CS5 (a): the table region given 255 cells, in the block triples (TC) and their post (PostC); the claim's statement is kept
    'Crc32MutA.lean': [(36, OLD36, OLD36.replace('RegionAt t 256 ft', 'RegionAt t 255 ft')),
                       (40, OLD40, OLD40.replace('RegionAt t 256 ft', 'RegionAt t 255 ft'))],
    # CS5 (b): hlen weakened to allow one byte more than buf's region
    'Crc32MutB.lean': [(145, OLD145, OLD145.replace('.toNat ≤ Lb)', '.toNat ≤ Lb + 1)'))],
}
lines = open(src, encoding='utf-8').read().split('\n')
for name, edits in MUTANTS.items():
    out = list(lines)
    for n, old, new in edits:
        if out[n - 1] != old or new == old:
            sys.exit('%s: line %d is not the expected text, or the edit is empty' % (name, n))
        out[n - 1] = new
    open(os.path.join(here, '..', 'attempts', name), 'x', encoding='utf-8').write('\n'.join(out))
    print('%s: lines %s changed' % (name, [e[0] for e in edits]))
