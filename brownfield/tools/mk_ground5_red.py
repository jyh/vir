#!/usr/bin/env python3
"""mk_ground5_red.py — STATUS-vir row 744 step 5 (PREDICTIONS-HARDENED-GS-5): red 8 from Brownfield/S2B/X86WitCr.lean by ONE
replacement (needle exactly once): the table length argument word at env0 + 8, 256 -> 255. Prints the site: 1-based line :
0-based codepoint column of the `decide` on the `| 1, _ =>` line (driverCall_cr's `words` arm j = 1, the file's only `words`
proof), mk_sumcopy_wit_j.py's form.
usage: python3 -I tools/mk_ground5_red.py [--dry DIR] [--check]   (run from brownfield/)   rc 2 on a needle or site miss."""
import os
import sys

SRC = 'Brownfield/S2B/X86WitCr.lean'
DST = 'attempts/X86WitCrMutL.lean'
NEEDLE = '(layCr.env0 + 8) (BitVec.ofNat 64 256) 8'
REPL = '(layCr.env0 + 8) (BitVec.ofNat 64 255) 8'
HEAD = '-- MUTANT (row 744 step 5, GV3 red 8): X86WitCr with the table length argument word written as 255\n'


def die(msg):
    print('mk_ground5_red: REFUSED: ' + msg, file=sys.stderr)
    sys.exit(2)


def main(argv):
    t = open(SRC, encoding='utf-8').read()
    n = t.count(NEEDLE)
    if n != 1:
        die('needle occurs %d times (exactly 1 required)' % n)
    out = HEAD + t.replace(NEEDLE, REPL)
    ls = out.split('\n')
    sites = ['%d:%d' % (i + 1, l.find('decide')) for i, l in enumerate(ls) if l.strip().startswith('| 1, _ =>')]
    if len(sites) != 1 or sites[0].endswith(':-1'):
        die('%d site lines (exactly 1 with a decide required)' % len(sites))
    print('%s site: %s' % (DST, sites[0]))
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
