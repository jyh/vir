#!/usr/bin/env python3
"""mk_cares_a1_x86j_s4_red.py — STATUS-vir row 771 stage 2a (PREDICTIONS-CARES-A1-X86J-2 W4): the BACKWARD red of
S2B/Item5X86EA1j.lean, its room bound rebuilt on 1.11.0's relation (which needs the off-bug hypothesis), from the GREEN module file:

usage: python3 -I tools/mk_cares_a1_x86j_s4_red.py   (run from brownfield/; writes attempts/Item5X86EA1jRedRel.lean, 'x')

  line 121: `    have h := cares_rel_a1 name fn z` -> `    have h := Brownfield.CR.cares_rel name fn z`; nothing else.
Checks (refuse, rc 1): the line is exactly that text and line 122 is `    omega`; exactly one line differs."""
import sys

SRC = 'Brownfield/S2B/Item5X86EA1j.lean'
OUT = 'attempts/Item5X86EA1jRedRel.lean'
L = 121
OLD = '    have h := cares_rel_a1 name fn z\n'
NEW = '    have h := Brownfield.CR.cares_rel name fn z\n'


def main():
    lines = open(SRC, encoding='utf-8').read().splitlines(keepends=True)
    if lines[L - 1] != OLD or lines[L] != '    omega\n':
        raise SystemExit('mk_cares_a1_x86j_s4_red: REFUSED, lines %d-%d are %r' % (L, L + 1, lines[L - 1:L + 1]))
    out = lines[:L - 1] + [NEW] + lines[L:]
    if sum(1 for a, b in zip(lines, out) if a != b) != 1:
        raise SystemExit('mk_cares_a1_x86j_s4_red: REFUSED, not exactly one line differs')
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(''.join(out))
    print('mk_cares_a1_x86j_s4_red: wrote %s (line %d: cares_rel_a1 -> 1.11.0 cares_rel)' % (OUT, L))
    return 0


if __name__ == '__main__':
    sys.exit(main())
