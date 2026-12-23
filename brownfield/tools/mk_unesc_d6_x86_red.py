#!/usr/bin/env python3
"""mk_unesc_d6_x86_red.py — STATUS-vir row 586 stage 4 (PREDICTIONS-SUDO-D6-X86 UX5): write the pinned red, never by hand.

usage: python3 -I tools/mk_unesc_d6_x86_red.py      (any cwd)
attempts/X86UvMutE.lean = Brownfield/S2B/X86Uv.lean with ONE line changed: in `h0`'s s2_init call, `(envRel_cap2 hfR huR)` becomes
`(envRel_cap2 huR hfR)` (the regions swapped against Γ₀'s order [from, user_args]). The occurrence inside word_no_fault is left
alone. Pinned: TWO errors (RESULTS-STRLCPY-X86 SX5's measured rule): the argument's mismatch and "unsolved goals" at unesc_x86's
`:= by`. The output must not exist (opened 'x'). Prints the changed line. (Row 585's tools/mk_strlcpy_x86_red.py, with D6's line.)
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'X86Uv.lean')
OUT = os.path.join(ROOT, 'attempts', 'X86UvMutE.lean')
OLD = '(uv_ok2 size k hszR hkR) (envRel_cap2 hfR huR) hL\' hM\n'
NEW = '(uv_ok2 size k hszR hkR) (envRel_cap2 huR hfR) hL\' hM\n'


def main():
    s = open(SRC, encoding='utf-8').read()
    if s.count(OLD) != 1:
        raise SystemExit('REFUSED: the h0 line occurs %d times' % s.count(OLD))
    line = s[:s.index(OLD)].count('\n') + 1
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(s.replace(OLD, NEW))
    print('%s: changed line :%d' % (os.path.relpath(OUT, ROOT), line))
    return 0


if __name__ == '__main__':
    sys.exit(main())
