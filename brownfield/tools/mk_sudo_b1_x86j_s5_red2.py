#!/usr/bin/env python3
"""mk_sudo_b1_x86j_s5_red2.py — STATUS-vir row 774, PREDICTIONS-SUDO-B1-X86J-3 ADDENDUM 1: the REPLACEMENT red for the byte-count
arm, after R1 (bytesBj_eq at p1's count) ABORTED (bf-693: `Stack overflow detected`, EXIT=134, no error line; a seat
card, which I had and did not apply). The count/bound split exists so a red changes only the SMALL decision:
this red sets `bytesBj_lt`'s bound to p1's count + 1 (453626), so the `decide` after `rw [bytesBj_eq]` must decide
488554 < 453626, false: "B1's code does not fit in p1's". `hbytesBj` (Nat.lt_trans … (by decide): 453626 < 2 ^ 64) and
`hcanonBj` (omega under a stronger bound) stay clean.

usage: python3 -I tools/mk_sudo_b1_x86j_s5_red2.py [--dry-run DIR]   (run from brownfield/; reads S2B/X86WitBj.lean, writes
       attempts/X86WitBjMutL.lean, 'x'); prints the predicted site from the mutant's text."""
import os
import sys

OLD = ') < 2 ^ 40 := by\n  rw [bytesBj_eq]; decide\n'
NEW = ') < 453626 := by\n  rw [bytesBj_eq]; decide\n'
t = open(os.path.join('Brownfield', 'S2B', 'X86WitBj.lean'), encoding='utf-8').read()
if t.count(OLD) != 1:
    raise SystemExit('mk_sudo_b1_x86j_s5_red2: REFUSED, anchor occurs %d times' % t.count(OLD))
m = t.replace(OLD, NEW)
lines = m.split('\n')
i = next(j for j, l in enumerate(lines) if l.startswith('theorem bytesBj_lt '))
print('X86WitBjMutL: predicted ONE error at :%d:%d (the `decide` after the rw)' % (i + 2, lines[i + 1].index('decide')))
d = sys.argv[sys.argv.index('--dry-run') + 1] if '--dry-run' in sys.argv else 'attempts'
with open(os.path.join(d, 'X86WitBjMutL.lean'), 'x', encoding='utf-8') as f:
    f.write(m)
print('wrote %s' % os.path.join(d, 'X86WitBjMutL.lean'))
