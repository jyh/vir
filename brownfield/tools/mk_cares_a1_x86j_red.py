#!/usr/bin/env python3
"""mk_cares_a1_x86j_red.py — STATUS-vir row 771 stage 1 (PREDICTIONS-CARES-A1-X86J-1 Z4): the red of S2B/SrcKA1j.lean, A1's len++
lemma (k8R) pointed at the default's tag, from the GREEN module file, never retyped:

usage: python3 -I tools/mk_cares_a1_x86j_red.py   (run from brownfield/; writes attempts/SrcKA1jRedB8.lean, 'x')

  line 57, `  refine goR 8 rfl rfl rfl ?_; vnorm FatKA1j_subst` inside `theorem k8R`, becomes `refine goR 9 …`; nothing else.
Checks (refuse, rc 1): the line is exactly that text inside `theorem k8R`, and exactly one line differs."""
import sys

SRC = 'Brownfield/S2B/SrcKA1j.lean'
OUT = 'attempts/SrcKA1jRedB8.lean'
L = 57
OLD = '  refine goR 8 rfl rfl rfl ?_; vnorm FatKA1j_subst\n'
NEW = '  refine goR 9 rfl rfl rfl ?_; vnorm FatKA1j_subst\n'


def main():
    lines = open(SRC, encoding='utf-8').read().splitlines(keepends=True)
    if lines[L - 1] != OLD:
        raise SystemExit('mk_cares_a1_x86j_red: REFUSED, line %d is %r' % (L, lines[L - 1]))
    k = max(i for i in range(L) if lines[i].startswith('theorem '))
    if not lines[k].startswith('theorem k8R '):
        raise SystemExit('mk_cares_a1_x86j_red: REFUSED, line %d is not in k8R (%r)' % (L, lines[k][:30]))
    out = lines[:L - 1] + [NEW] + lines[L:]
    if sum(1 for a, b in zip(lines, out) if a != b) != 1:
        raise SystemExit('mk_cares_a1_x86j_red: REFUSED, not exactly one line differs')
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(''.join(out))
    print('mk_cares_a1_x86j_red: wrote %s (line %d: goR 8 -> goR 9)' % (OUT, L))
    return 0


if __name__ == '__main__':
    sys.exit(main())
