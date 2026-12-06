#!/usr/bin/env python3
"""mk_sudo_b1_red.py — STATUS-vir row 766 (PREDICTIONS-SUDO-B1-VALUE BV3): the spec red of `unesc_packed_b1_value`, a once-only
replacement into attempts/ from the GREEN module file, never retyped:

usage: python3 -I tools/mk_sudo_b1_red.py   (run from brownfield/; writes attempts/UnescB1RedSpec.lean, 'x')

  line 302 (the value's post) loses its NUL: `(put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)` -> `(put ua (joinS fr ff 0 zs) fu)`.
Checks (refuse, rc 1): line 302 is the claim's post line exactly (the same text also sits at line 317, unesc_versions_b1's, which is
left alone), the replacement hits once on that line, and the output differs from the green file on exactly one line."""
import sys

SRC = 'Brownfield/GreenUnescD6B1V.lean'
OUT = 'attempts/UnescB1RedSpec.lean'
LINE = 302
OLD = '      (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) := by\n'
NEW = '      (PostV fr ua Lf Lu ff vT (put ua (joinS fr ff 0 zs) fu)) := by\n'


def main():
    lines = open(SRC, encoding='utf-8').read().splitlines(keepends=True)
    if lines[LINE - 1] != OLD:
        raise SystemExit('mk_sudo_b1_red: REFUSED, line %d is %r' % (LINE, lines[LINE - 1]))
    if not lines[LINE - 5].startswith('theorem unesc_packed_b1_value '):
        raise SystemExit('mk_sudo_b1_red: REFUSED, line %d is not the value theorem\'s post' % LINE)
    out = lines[:LINE - 1] + [NEW] + lines[LINE:]
    diff = sum(1 for a, b in zip(lines, out) if a != b)
    if diff != 1 or len(out) != len(lines):
        raise SystemExit('mk_sudo_b1_red: REFUSED, %d lines differ' % diff)
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(''.join(out))
    print('mk_sudo_b1_red: wrote %s (line %d: the post without its NUL; 1 line differs)' % (OUT, LINE))
    return 0


if __name__ == '__main__':
    sys.exit(main())
