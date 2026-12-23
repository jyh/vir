#!/usr/bin/env python3
"""mk_ground2b_red.py — STATUS-vir row 744 step 2b (PREDICTIONS-HARDENED-GS-2b): red 3' from the edited
Brownfield/S2B/X86WitSfG.lean by ONE replacement (needle exactly once): `bytesSk_lt`'s bound 2 ^ 40 -> 2 ^ 16, its proof the
SMALL `rw [bytesSk_eq]; decide` (a seat card: a falsified big decide aborts, a small one fails cleanly).
Prints the site: 1-based line : 0-based codepoint column of the `decide` after `rw [bytesSk_eq];` (mk_sumcopy_wit_j.py's form).
usage: python3 -I tools/mk_ground2b_red.py [--dry DIR] [--check]   (run from brownfield/)   rc 2 on a needle or site miss."""
import os
import sys

SRC = 'Brownfield/S2B/X86WitSfG.lean'
DST = 'attempts/X86WitSfGMutB2.lean'
NEEDLE = '< 2 ^ 40 := by\n  rw [bytesSk_eq]; decide'
REPL = '< 2 ^ 16 := by\n  rw [bytesSk_eq]; decide'
HEAD = '-- MUTANT (row 744 step 2b, GB3 red 3\'): X86WitSfG with bytesSk_lt bound 2 ^ 40 -> 2 ^ 16 (the small decide)\n'


def die(msg):
    print('mk_ground2b_red: REFUSED: ' + msg, file=sys.stderr)
    sys.exit(2)


def main(argv):
    t = open(SRC, encoding='utf-8').read()
    n = t.count(NEEDLE)
    if n != 1:
        die('needle occurs %d times (exactly 1 required)' % n)
    out = HEAD + t.replace(NEEDLE, REPL)
    ls = out.split('\n')
    site = None
    for i, l in enumerate(ls):
        if l.strip() == 'rw [bytesSk_eq]; decide' and i > 0 and '2 ^ 16' in ls[i - 1]:
            site = '%d:%d' % (i + 1, l.find('decide'))
    if site is None:
        die('no site')
    print('%s site: %s' % (DST, site))
    if '--check' in argv:
        cur = open(DST, encoding='utf-8').read() if os.path.exists(DST) else None
        print('check %s: %s' % (DST, 'EQUAL' if cur == out else 'DIFFER'))
        return 0 if cur == out else 1
    dry = argv[argv.index('--dry') + 1] if '--dry' in argv else None
    p = os.path.join(dry, DST) if dry else DST
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w' if dry else 'x', encoding='utf-8') as f:
        f.write(out)
    print('wrote %s (%d lines)' % (p, out.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
