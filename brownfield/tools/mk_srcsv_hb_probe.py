#!/usr/bin/env python3
"""mk_srcsv_hb_probe.py — STATUS-vir row 585 stage 3: a MEASUREMENT probe, never a proof. Written after bf-262/263/264 died at
the same site (SrcSv :112:33, a simp past 200,000 heartbeats) under two different fixes, both of which named a single expensive
step. The rival reading is CUMULATIVE: s2R walks two trips (its zero case and its succ case) in one declaration, and the budget is
per declaration. This probe asks the declaration itself.

usage: python3 -I tools/mk_srcsv_hb_probe.py      (any cwd)
attempts/SrcSvHB.lean = Brownfield/S2B/SrcSv.lean with exactly two insertions: `import Mathlib.Util.CountHeartbeats` after its
last import, and `#count_heartbeats in` before s2R's docstring (a docstring before `… in` is a parse error: bf-200). count_heartbeats runs s2R with no limit and REPORTS what it used;
any error past block 3, which the timeout hid, then shows as well. Built in audit mode; nothing imports it. Opened 'x'.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcSv.lean')
OUT = os.path.join(ROOT, 'attempts', 'SrcSvHB.lean')


def main():
    s = open(SRC, encoding='utf-8').read()
    imp = 'import Brownfield.GreenStrlcpyCv2\n'
    thm = '\n/-- The copy loop at while.cond (block 2)'
    if s.count(imp) != 1 or s.count(thm) != 1:
        raise SystemExit('REFUSED: anchors found %d and %d times' % (s.count(imp), s.count(thm)))
    s = s.replace(imp, imp + 'import Mathlib.Util.CountHeartbeats\n').replace(thm, '\n#count_heartbeats in' + thm)
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(s)
    print('wrote %s (%d B)' % (OUT, len(s.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main())
