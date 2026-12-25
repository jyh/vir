#!/usr/bin/env python3
"""mk_alloc_link_red.py — STATUS-vir row 599 (PREDICTIONS-ALLOC-LINK AL4): write the pinned red, never by hand.

usage: python3 -I tools/mk_alloc_link_red.py      (any cwd; paths from this file's location)
attempts/AllocLinkSfMut.lean = Brownfield/AllocLinkSf.lean with ONE application removed: `VIRL2.frame (RegionAt pb 16 g) (greenL …)`
becomes `(greenL …)`, so the default term's triple keeps greenL's own precondition. Pinned: ONE error, at alloc_frame_triples's
pair; 0 in alloc_frame_value. The output must not exist (opened 'x').
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'AllocLinkSf.lean')
OUT = os.path.join(ROOT, 'attempts', 'AllocLinkSfMut.lean')
OLD = "VIRL2.frame (RegionAt pb 16 g) (greenL p n L f hn1 hn2 hL hf)"
NEW = "(greenL p n L f hn1 hn2 hL hf)"


def main():
    text = open(SRC, encoding='utf-8').read()
    if text.count(OLD) != 1:
        raise SystemExit('REFUSED: the frame application occurs %d times' % text.count(OLD))
    lines = text.split('\n')
    line = next(i for i, l in enumerate(lines) if OLD in l)
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(text.replace(OLD, NEW))
    print('%s: changed line :%d' % (os.path.relpath(OUT, ROOT), line + 1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
