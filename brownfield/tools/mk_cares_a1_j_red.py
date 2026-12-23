#!/usr/bin/env python3
"""mk_cares_a1_j_red.py — STATUS-vir row 765 (PREDICTIONS-CARES-A1-J AJ4): the red of GreenCaresA1J.lean, block 7's byte facts
deleted, from the GREEN module file, never retyped:

usage: python3 -I tools/mk_cares_a1_j_red.py   (run from brownfield/; writes attempts/CaresA1JRedB7.lean, 'x')

  lines 86-87 (`have hb7 …`, `have hb7' …`, kA7's two facts at block 7's read address) are deleted; nothing else changes.
Checks (refuse, rc 1): the two lines are exactly those `have`s inside `theorem kA7`, and the output is the green file minus them."""
import sys

SRC = 'Brownfield/GreenCaresA1J.lean'
OUT = 'attempts/CaresA1JRedB7.lean'
L1, L2 = 86, 87
OLD1 = '  have hb7 : 0 ≤ fn (name + 0) ∧ fn (name + 0) ≤ 255 := hbyte 0 (Int.le_refl 0) h0L\n'
OLD2 = "  have hb7' : 0 ≤ fn name ∧ fn name ≤ 255 := by simpa only [Int.add_zero] using hb7\n"


def main():
    lines = open(SRC, encoding='utf-8').read().splitlines(keepends=True)
    if lines[L1 - 1] != OLD1 or lines[L2 - 1] != OLD2:
        raise SystemExit('mk_cares_a1_j_red: REFUSED, lines %d-%d are %r' % (L1, L2, lines[L1 - 1:L2]))
    k = max(i for i in range(L1) if lines[i].startswith('theorem '))
    if not lines[k].startswith('theorem kA7 '):
        raise SystemExit('mk_cares_a1_j_red: REFUSED, the facts are not in kA7 (%r)' % lines[k][:40])
    out = lines[:L1 - 1] + lines[L2:]
    if len(out) != len(lines) - 2 or ''.join(out).count('hb7') != 0:
        raise SystemExit('mk_cares_a1_j_red: REFUSED, the output is not the green file minus the two facts')
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(''.join(out))
    print('mk_cares_a1_j_red: wrote %s (lines %d-%d deleted: hb7, hb7\')' % (OUT, L1, L2))
    return 0


if __name__ == '__main__':
    sys.exit(main())
