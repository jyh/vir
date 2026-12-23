#!/usr/bin/env python3
"""mk_cares_size_x86_red.py — STATUS-vir row 722 stage 4 (PREDICTIONS-CARES-SIZE-X86 ZX5): write the pinned red, never by hand.

usage: python3 -I tools/mk_cares_size_x86_red.py      (any cwd; paths are taken from this file's location)
attempts/X86ZvMutV.lean is Brownfield/S2B/X86Zv.lean with ONE line deleted: cares_size_x86_value's `rw` by zv_value_typed's first
conjunct (the value). Every other byte is kept. Pinned: ONE error, at the `h` of cares_size_x86_value's final `exact ⟨mm, h⟩` (h
then relates `valOf w`, not strlen + 2); 0 errors in zv_noFaultPV. The output must not exist (opened 'x'). Prints the deleted
line's number and the final exact's line and `h` column (from 0, in characters). (Row 588's tools/mk_adler_x86_red.py.)
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'X86Zv.lean')
OUT = os.path.join(ROOT, 'attempts', 'X86ZvMutV.lean')
LINE = '  rw [(zv_value_typed name z Ln fn hz0 hzL hzero hnz hz63 σ σf hP hd hw a w σ\' hs hwv).1] at h'


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    hits = [i for i, l in enumerate(lines) if l == LINE]
    if len(hits) != 1:
        raise SystemExit('REFUSED: the value rewrite occurs on %d lines' % len(hits))
    del lines[hits[0]]
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    e = next(i for i, l in enumerate(lines) if l == '  exact ⟨mm, h⟩')
    print('%s: deleted line %d; the final exact is now at :%d, its h at :%d:%d' % (
        os.path.relpath(OUT, ROOT), hits[0] + 1, e + 1, e + 1, lines[e].index('h⟩')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
