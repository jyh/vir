#!/usr/bin/env python3
"""mk_sudo_b1_x86j_red.py — STATUS-vir row 770 stage 1 (PREDICTIONS-SUDO-B1-X86J-1 X4): the red of S2B/SrcBj.lean, B1's NEW
block-5 lemma pointed at the wrong block, from the GREEN module file, never retyped:

usage: python3 -I tools/mk_sudo_b1_x86j_red.py   (run from brownfield/; writes attempts/SrcBjRedB5.lean, 'x')

  line 113, `  refine goR 5 rfl rfl rfl ?_; vrunRSNJ FatBj_subst` inside `theorem y5R`, becomes `refine goR 6 …`; nothing else.
Checks (refuse, rc 1): the line is exactly that text inside `theorem y5R`, and exactly one line differs."""
import sys

SRC = 'Brownfield/S2B/SrcBj.lean'
OUT = 'attempts/SrcBjRedB5.lean'
L = 113
OLD = '  refine goR 5 rfl rfl rfl ?_; vrunRSNJ FatBj_subst\n'
NEW = '  refine goR 6 rfl rfl rfl ?_; vrunRSNJ FatBj_subst\n'


def main():
    lines = open(SRC, encoding='utf-8').read().splitlines(keepends=True)
    if lines[L - 1] != OLD:
        raise SystemExit('mk_sudo_b1_x86j_red: REFUSED, line %d is %r' % (L, lines[L - 1]))
    k = max(i for i in range(L) if lines[i].startswith('theorem '))
    if not lines[k].startswith('theorem y5R '):
        raise SystemExit('mk_sudo_b1_x86j_red: REFUSED, line %d is not in y5R (%r)' % (L, lines[k][:30]))
    out = lines[:L - 1] + [NEW] + lines[L:]
    if sum(1 for a, b in zip(lines, out) if a != b) != 1:
        raise SystemExit('mk_sudo_b1_x86j_red: REFUSED, not exactly one line differs')
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(''.join(out))
    print('mk_sudo_b1_x86j_red: wrote %s (line %d: goR 5 -> goR 6)' % (OUT, L))
    return 0


if __name__ == '__main__':
    sys.exit(main())
