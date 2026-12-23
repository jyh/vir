#!/usr/bin/env python3
"""mk_strlcpy_x86_red.py — STATUS-vir row 585 stage 4 (PREDICTIONS-STRLCPY-X86 SX5): write the pinned red, never by hand.

usage: python3 -I tools/mk_strlcpy_x86_red.py      (any cwd)
attempts/X86SvMutE.lean = Brownfield/S2B/X86Sv.lean with ONE line changed: in `h0`'s s2_init call, `(envRel_cap2 hsR hdR)` becomes
`(envRel_cap2 hdR hsR)` (the regions swapped against Γ₀'s order). The occurrence inside word_no_fault is left alone. Pinned: ONE
error, at that argument; 0 elsewhere. The output must not exist (opened 'x'). Prints the changed line.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'X86Sv.lean')
OUT = os.path.join(ROOT, 'attempts', 'X86SvMutE.lean')
OLD = '(sv_ok2 dsize hdsR) (envRel_cap2 hsR hdR) hL\' hM\n'
NEW = '(sv_ok2 dsize hdsR) (envRel_cap2 hdR hsR) hL\' hM\n'


def main():
    s = open(SRC, encoding='utf-8').read()
    if s.count(OLD) != 1:
        raise SystemExit('REFUSED: the h0 line occurs %d times' % s.count(OLD))
    line = s[:s.index(OLD)].count('\n') + 1
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(s.replace(OLD, NEW))
    print('%s: changed line :%d' % (OUT, line))
    return 0


if __name__ == '__main__':
    sys.exit(main())
