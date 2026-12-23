#!/usr/bin/env python3
"""mk_cares_size_statics_red.py — STATUS-vir row 722 stage 2 (PREDICTIONS-CARES-SIZE-STATICS ZS5): write the pinned red, never by hand.

usage: python3 -I tools/mk_cares_size_statics_red.py      (any cwd; paths from this file's location)
attempts/StaticsZvMutL.lean = Brownfield/S2B/StaticsZv.lean with ONE line changed: zv_link's cap list `[cap name]` becomes
`[cap (name + 1)]` (one cap, so there is no order to reverse; a different cap value, as adler's AS5). Every other byte is kept.
Pinned: TWO errors, both on zv_link (the rfl-theorem check, on its docstring line, and the term); 0 elsewhere. The output must
not exist (opened 'x'). Prints the changed line, zv_link's line, and the `rfl`'s column (from 0).
(Row 586's tools/mk_unesc_d6_statics_red.py, with cares_size_fixed's line.)
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'StaticsZv.lean')
OUT = os.path.join(ROOT, 'attempts', 'StaticsZvMutL.lean')
OLD = "raiseT (lowerT (instL 0 [.const (.cap name)] eTyZ)) = ZV.eZv' name := rfl"
NEW = "raiseT (lowerT (instL 0 [.const (.cap (name + 1))] eTyZ)) = ZV.eZv' name := rfl"


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    hits = [i for i, l in enumerate(lines) if OLD in l]
    if len(hits) != 1:
        raise SystemExit('REFUSED: the zv_link line occurs %d times' % len(hits))
    lines[hits[0]] = lines[hits[0]].replace(OLD, NEW)
    decl = next(i for i, l in enumerate(lines) if l.startswith('theorem zv_link '))
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    print('%s: changed line :%d; theorem zv_link at :%d; its rfl at :%d:%d' % (
        os.path.relpath(OUT, ROOT), hits[0] + 1, decl + 1, hits[0] + 1, lines[hits[0]].rindex('rfl')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
