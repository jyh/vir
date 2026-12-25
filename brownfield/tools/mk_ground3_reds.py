#!/usr/bin/env python3
"""mk_ground3_reds.py — STATUS-vir row 744 step 3 (PREDICTIONS-HARDENED-GS-3): the step's two reds from its two hand-written
objects, each ONE replacement whose needle occurs exactly once, with each red's predicted site (1-based line : 0-based
codepoint column, the finder form of mk_sumcopy_wit_j.py, which read row 740's :29:74).
  red 5  attempts/X86WitStMutL.lean from Brownfield/S2B/X86WitSt.lean: the dst length argument word (env0 + 24) 16 -> 15;
         site: the `decide` on the `| 3, _ =>` line (driverCall_st's `words` arm j = 3; the file's only `words` proof).
  red 6  attempts/X86WitAdMutB.lean from Brownfield/S2B/X86WitAd.lean: bytesAd_lt's bound 2 ^ 40 -> 2 ^ 16 (its proof is the
         SMALL `rw [bytesAd_eq]; decide`); site: that `decide`.
usage: python3 -I tools/mk_ground3_reds.py [--dry DIR] [--check]   (run from brownfield/)   rc 2 on a needle or site miss."""
import os
import sys

REDS = [
    ('Brownfield/S2B/X86WitSt.lean', 'attempts/X86WitStMutL.lean',
     '(laySc.env0 + 24) (BitVec.ofNat 64 16) 8', '(laySc.env0 + 24) (BitVec.ofNat 64 15) 8',
     '-- MUTANT (row 744 step 3, GT3 red 5): X86WitSt with the dst length argument word written as 15\n',
     lambda l, prev: l.strip().startswith('| 3, _ =>')),
    ('Brownfield/S2B/X86WitAd.lean', 'attempts/X86WitAdMutB.lean',
     '< 2 ^ 40 := by\n  rw [bytesAd_eq]; decide', '< 2 ^ 16 := by\n  rw [bytesAd_eq]; decide',
     '-- MUTANT (row 744 step 3, GT3 red 6): X86WitAd with bytesAd_lt bound 2 ^ 40 -> 2 ^ 16 (the small decide)\n',
     lambda l, prev: l.strip() == 'rw [bytesAd_eq]; decide' and '2 ^ 16' in prev),
]


def die(msg):
    print('mk_ground3_reds: REFUSED: ' + msg, file=sys.stderr)
    sys.exit(2)


def main(argv):
    dry = argv[argv.index('--dry') + 1] if '--dry' in argv else None
    bad = 0
    for src, dst, needle, repl, head, pred in REDS:
        t = open(src, encoding='utf-8').read()
        n = t.count(needle)
        if n != 1:
            die('%s: needle occurs %d times (exactly 1 required)' % (src, n))
        out = head + t.replace(needle, repl)
        ls = out.split('\n')
        sites = ['%d:%d' % (i + 1, l.find('decide')) for i, l in enumerate(ls) if pred(l, ls[i - 1] if i else '')]
        if len(sites) != 1 or sites[0].endswith(':-1'):
            die('%s: %d site lines (exactly 1 with a decide required)' % (dst, len(sites)))
        print('%s site: %s' % (dst, sites[0]))
        if '--check' in argv:
            cur = open(dst, encoding='utf-8').read() if os.path.exists(dst) else None
            print('check %s: %s' % (dst, 'EQUAL' if cur == out else 'DIFFER'))
            bad += cur != out
            continue
        p = os.path.join(dry, dst) if dry else dst
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w' if dry else 'x', encoding='utf-8') as f:
            f.write(out)
        print('wrote %s (%d lines)' % (p, out.count('\n')))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
