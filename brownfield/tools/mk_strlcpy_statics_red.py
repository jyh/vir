#!/usr/bin/env python3
"""mk_strlcpy_statics_red.py — STATUS-vir row 585 stage 2 (PREDICTIONS-STRLCPY-STATICS SS5): write the pinned red, never by hand.

usage: python3 -I tools/mk_strlcpy_statics_red.py      (any cwd; paths from this file's location)
attempts/StaticsSvMutL.lean = Brownfield/S2B/StaticsSv.lean with ONE line changed: sv_link's cap list `[cap s, cap d]` becomes
`[cap d, cap s]` (Γ₀'s order reversed). Every other byte is kept. Pinned: TWO errors, both on sv_link (the rfl-theorem check and
the term); 0 elsewhere. The output must not exist (opened 'x'). Prints the changed line and sv_link's line.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'StaticsSv.lean')
OUT = os.path.join(ROOT, 'attempts', 'StaticsSvMutL.lean')
OLD = "raiseT (lowerT (instL 0 [.const (.cap s), .const (.cap d)] (eTyS dsize))) = SV.eSv' d s dsize := rfl"
NEW = "raiseT (lowerT (instL 0 [.const (.cap d), .const (.cap s)] (eTyS dsize))) = SV.eSv' d s dsize := rfl"


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    hits = [i for i, l in enumerate(lines) if OLD in l]
    if len(hits) != 1:
        raise SystemExit('REFUSED: the sv_link line occurs %d times' % len(hits))
    lines[hits[0]] = lines[hits[0]].replace(OLD, NEW)
    decl = next(i for i, l in enumerate(lines) if l.startswith('theorem sv_link '))
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    print('%s: changed line :%d; theorem sv_link at :%d' % (OUT, hits[0] + 1, decl + 1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
