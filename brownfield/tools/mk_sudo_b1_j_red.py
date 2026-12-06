#!/usr/bin/env python3
"""mk_sudo_b1_j_red.py — STATUS-vir row 768 (PREDICTIONS-SUDO-B1-J BJ4): the red of GreenUnescD6B1J.lean, d3V's byte fact for
from[o + 1] deleted, from the GREEN module file, never retyped:

usage: python3 -I tools/mk_sudo_b1_j_red.py   (run from brownfield/; writes attempts/UnescB1JRedB5.lean, 'x')

  line 147 (`have hbo1 …`, the fact B1's NEW block 5 reads first) is deleted; nothing else changes.
Checks (refuse, rc 1): the line is exactly that `have` inside `theorem d3V`, and the output is the green file minus it."""
import sys

SRC = 'Brownfield/GreenUnescD6B1J.lean'
OUT = 'attempts/UnescB1JRedB5.lean'
L = 147
OLD = '      have hbo1 : 0 ≤ ff (fr + (o + 1)) ∧ ff (fr + (o + 1)) ≤ 255 := hbyte (o + 1) (by omega) (by omega)\n'


def main():
    lines = open(SRC, encoding='utf-8').read().splitlines(keepends=True)
    if lines[L - 1] != OLD:
        raise SystemExit('mk_sudo_b1_j_red: REFUSED, line %d is %r' % (L, lines[L - 1]))
    k = max(i for i in range(L) if lines[i].startswith('theorem '))
    if not lines[k].startswith('theorem d3V '):
        raise SystemExit('mk_sudo_b1_j_red: REFUSED, the fact is not in d3V (%r)' % lines[k][:40])
    out = lines[:L - 1] + lines[L:]
    # the `have`, not the name: B1's block-5 comment names `hbo1` on purpose (row 768's first run refused on it)
    if len(out) != len(lines) - 1 or ''.join(out).count('have hbo1') != 0:
        raise SystemExit('mk_sudo_b1_j_red: REFUSED, the output is not the green file minus the fact')
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(''.join(out))
    print('mk_sudo_b1_j_red: wrote %s (line %d deleted: hbo1)' % (OUT, L))
    return 0


if __name__ == '__main__':
    sys.exit(main())
