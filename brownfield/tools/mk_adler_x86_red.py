#!/usr/bin/env python3
"""mk_adler_x86_red.py — STATUS-vir row 588 stage 4 (PREDICTIONS-ADLER-X86 AX5): write the pinned red, never by hand.

usage: python3 -I tools/mk_adler_x86_red.py      (any cwd; paths are taken from this file's location)
attempts/X86AvMutV.lean is Brownfield/S2B/X86Av.lean with ONE line deleted: adler_x86's `rw` by av_value_typed's first conjunct
(the value). Every other byte is kept. Pinned: ONE error, at adler_x86's final `exact ⟨mm, h⟩` (h then relates `valOf w`, not
adler's value); 0 errors in av_noFaultP. The output must not exist (opened 'x'). Prints the deleted line's number.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'X86Av.lean')
OUT = os.path.join(ROOT, 'attempts', 'X86AvMutV.lean')
LINE = '  rw [(av_value_typed adler b L f len hlen hL hb0 σ σf hP hd hw a w σ\' hs hwv).1] at h'


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    hits = [i for i, l in enumerate(lines) if l == LINE]
    if len(hits) != 1:
        raise SystemExit('REFUSED: the value rewrite occurs on %d lines' % len(hits))
    del lines[hits[0]]
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    e = next(i for i, l in enumerate(lines) if l == '  exact ⟨mm, h⟩') + 1
    print('%s: deleted line %d; the final exact is now at :%d' % (os.path.relpath(OUT, ROOT), hits[0] + 1, e))
    return 0


if __name__ == '__main__':
    sys.exit(main())
