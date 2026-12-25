#!/usr/bin/env python3
"""row928_mutants.py — STATUS-vir row 928 (PREDICTIONS-CHAIN-LOGS-928 Add. 1, LT5 and LT7): the `--late` clauses go RED on their
mutants, each one exact text replacement run in memory by tools/row916_mutants.run (no file is edited):
  N1 the loop drops the late numbers: reds L4 only (the late plant reads 2·0 with late).
  N2 the population takes every NO-SPAN number (D1 as pinned): reds L5 only (LATE no longer equals the past-end population).
then the LATE plant (adler plain S2B gains bf-299, inside X86Gen's span): `--late` is REFUSED, rc 5; then the anchor census:
every older mutant's text (row916 M4-M6, row918 M11, row924 M1-M2, row927 T1-T3) and N1-N2's occurs exactly once.

usage (from brownfield/): python3 -I -B object-NEXT887/row928/row928_mutants.py   (rc 0 iff all hold)"""
import contextlib
import io
import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(BF, 'tools'))
sys.path.insert(0, os.path.join(BF, 'object-NEXT887', 'row924'))
sys.path.insert(0, os.path.join(BF, 'object-NEXT887', 'row927'))
sys.dont_write_bytecode = True
import row916_mutants as R  # noqa: E402
import row918_mutants as R18  # noqa: E402
import row924_mutants as R24  # noqa: E402
import row927_mutants as R27  # noqa: E402

N = [('N1 the loop drops the late numbers', "    for n in list(range(lo, hi + 1)) + list(late):\n",
      "    for n in list(range(lo, hi + 1)):\n", ['L4']),
     ('N2 every NO-SPAN number is past (D1)', "            (past if n > hi else before).add(n)\n",
      "            past.add(n)\n", ['L5'])]
PLANT = ("    'adler plain S2B (row 588)': [304],\n", "    'adler plain S2B (row 588)': [299, 304],\n")


def planted_late():
    """main(--late) over the source with PLANT applied, in memory: (rc, the REFUSED line or the first line printed)"""
    path = os.path.join(BF, 'tools', 'chain_logs.py')
    src = open(path, encoding='utf-8').read()
    if src.count(PLANT[0]) != 1:
        return None, 'ANCHOR COUNT %d' % src.count(PLANT[0])
    m = types.ModuleType('chain_logs_plant')
    m.__file__ = path
    buf = io.StringIO()
    exec(compile(src.replace(*PLANT), path, 'exec'), m.__dict__)
    try:
        with contextlib.redirect_stdout(buf):
            rc = m.main(['chain_logs.py', '--late'])
        return rc, (buf.getvalue().splitlines() or [''])[0]
    except m.Refuse as e:
        return 5, 'REFUSED: %s' % e


def main():
    bad = 0
    for name, old, new, want in N:
        rc, arms = R.run('chain_logs.py', old, new)
        ok = rc == 1 and arms == want
        bad += not ok
        print('chain_logs.py  %-40s rc=%s red=%s want=%s %s' % (name, rc, arms, want, 'RED as named' if ok else 'NOT AS NAMED'))
    rc, line = planted_late()
    ok = rc == 5 and line.startswith('REFUSED: LATE bf-299 of adler plain S2B: inside the span of')
    bad += not ok
    print('LATE plant (adler + bf-299)  rc=%s %s  %s' % (rc, line, 'REFUSED as named' if ok else 'NOT AS NAMED'))
    src = open(os.path.join(BF, 'tools', 'chain_logs.py'), encoding='utf-8').read()
    anchors = [(n, o) for tool, n, o, _, _ in R.MUTANTS if tool == 'chain_logs.py'] + \
              [(n, o) for tool, n, o, _, _ in R18.MUTANTS if tool == 'chain_logs.py'] + [(n, o) for n, o, _, _, _ in R24.M] + \
              [(n, o) for n, o, _, _ in R27.T] + [(n, o) for n, o, _, _ in N] + [('the LATE plant', PLANT[0])]
    for n, o in anchors:
        c = src.count(o)
        bad += c != 1
        print('anchor %-44s occurs %d' % (n, c))
    total = len(N) + 1 + len(anchors)
    print('row928_mutants: %d of %d hold (%d mutants, 1 plant, %d anchors)' % (total - bad, total, len(N), len(anchors)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
