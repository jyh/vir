#!/usr/bin/env python3
"""mk_sumcopy_statics_red.py — STATUS-vir row 595 stage 2 (PREDICTIONS-SUMCOPY-STATICS SF6): write the pinned red, never by hand.

usage: python3 -I tools/mk_sumcopy_statics_red.py      (any cwd; paths from this file's location)
attempts/StaticsSfMutL.lean = Brownfield/S2B/StaticsSf.lean with ONE line changed: sf_link's cap list `[cap pb, cap p]` becomes
`[cap p, cap pb]` (Γ₀'s order reversed). Every other byte is kept. Pinned: TWO errors, both on sf_link (the rfl-theorem check and
the term); 0 elsewhere. The output must not exist (opened 'x'). Prints the changed line and sf_link's line.
(tools/mk_strlcpy_statics_red.py's form, re-aimed.)
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'StaticsSf.lean')
OUT = os.path.join(ROOT, 'attempts', 'StaticsSfMutL.lean')
OLD = "raiseT (lowerT (instL 0 [.const (.cap pb), .const (.cap p)] (eTyF n))) = SF.eSf' pb p n := rfl"
NEW = "raiseT (lowerT (instL 0 [.const (.cap p), .const (.cap pb)] (eTyF n))) = SF.eSf' pb p n := rfl"


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    hits = [i for i, l in enumerate(lines) if OLD in l]
    if len(hits) != 1:
        raise SystemExit('REFUSED: the sf_link line occurs %d times' % len(hits))
    lines[hits[0]] = lines[hits[0]].replace(OLD, NEW)
    decl = next(i for i, l in enumerate(lines) if l.startswith('theorem sf_link '))
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    print('%s: changed line :%d; theorem sf_link at :%d' % (os.path.relpath(OUT, ROOT), hits[0] + 1, decl + 1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
