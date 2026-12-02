#!/usr/bin/env python3
"""mk_unesc_d6_statics_red.py — STATUS-vir row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS US5): write the pinned red, never by hand.

usage: python3 -I tools/mk_unesc_d6_statics_red.py      (any cwd; paths from this file's location)
attempts/StaticsUvMutL.lean = Brownfield/S2B/StaticsUv.lean with ONE line changed: uv_link's cap list `[cap fr, cap ua]` becomes
`[cap ua, cap fr]` (Γ₀'s order reversed). Every other byte is kept. Pinned: TWO errors, both on uv_link (the rfl-theorem check and
the term); 0 elsewhere. The output must not exist (opened 'x'). Prints the changed line and uv_link's line.
(Row 585's tools/mk_strlcpy_statics_red.py, with D6's line.)
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'StaticsUv.lean')
OUT = os.path.join(ROOT, 'attempts', 'StaticsUvMutL.lean')
OLD = "raiseT (lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k))) = UV.eUv' ua size fr k := rfl"
NEW = "raiseT (lowerT (instL 0 [.const (.cap ua), .const (.cap fr)] (eTyU size k))) = UV.eUv' ua size fr k := rfl"


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    hits = [i for i, l in enumerate(lines) if OLD in l]
    if len(hits) != 1:
        raise SystemExit('REFUSED: the uv_link line occurs %d times' % len(hits))
    lines[hits[0]] = lines[hits[0]].replace(OLD, NEW)
    decl = next(i for i, l in enumerate(lines) if l.startswith('theorem uv_link '))
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    print('%s: changed line :%d; theorem uv_link at :%d' % (os.path.relpath(OUT, ROOT), hits[0] + 1, decl + 1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
