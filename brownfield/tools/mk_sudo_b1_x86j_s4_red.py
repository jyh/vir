#!/usr/bin/env python3
"""mk_sudo_b1_x86j_s4_red.py — STATUS-vir row 770 stage 2 (PREDICTIONS-SUDO-B1-X86J-2 Y4): the BACKWARD red of S2B/Item5X86Bj.lean,
the version theorem rebuilt on the VULNERABLE p1's x86 value, from the GREEN module file, never retyped:

usage: python3 -I tools/mk_sudo_b1_x86j_s4_red.py   (run from brownfield/; writes attempts/Item5X86BjRedP1.lean, 'x')

  line 62: `unesc_b1_x86j_value ua fr size k` -> `unesc_p1_x86j_value ua fr size k`; nothing else.
Checks (refuse, rc 1): the text occurs once, on line 62, and exactly one line differs."""
import sys

SRC = 'Brownfield/S2B/Item5X86Bj.lean'
OUT = 'attempts/Item5X86BjRedP1.lean'
L = 62
OLD, NEW = 'unesc_b1_x86j_value ua fr size k', 'unesc_p1_x86j_value ua fr size k'


def main():
    text = open(SRC, encoding='utf-8').read()
    lines = text.splitlines(keepends=True)
    if text.count(OLD) != 1 or OLD not in lines[L - 1]:
        raise SystemExit('mk_sudo_b1_x86j_s4_red: REFUSED, %r occurs %d times / not on line %d' % (OLD, text.count(OLD), L))
    out = lines[:L - 1] + [lines[L - 1].replace(OLD, NEW)] + lines[L:]
    if sum(1 for a, b in zip(lines, out) if a != b) != 1:
        raise SystemExit('mk_sudo_b1_x86j_s4_red: REFUSED, not exactly one line differs')
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(''.join(out))
    print('mk_sudo_b1_x86j_s4_red: wrote %s (line %d: B1 x86 value -> p1 x86 value)' % (OUT, L))
    return 0


if __name__ == '__main__':
    sys.exit(main())
