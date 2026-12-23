#!/usr/bin/env python3
"""row918_mutants.py — STATUS-vir row 918: chain_logs' selftest arm L5 (OWNED BY) goes RED on its mutant, by row916_mutants'
runner (one exact text replacement, run in memory with the tool's own path as __file__; no file is edited).

usage: python3 -I tools/row918_mutants.py      (any cwd; rc 0 iff every mutant reds exactly the arms it names)"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import row916_mutants as R  # noqa: E402

MUTANTS = [
    ('chain_logs.py', 'M11 no owner lookup (ownership empty)', "    own = {}\n    for title, span, stages in chains:\n",
     "    return {}\n    own = {}\n    for title, span, stages in chains:\n", 'L5'),
]


def main():
    bad = 0
    for tool, name, old, new, arm in MUTANTS:
        rc, arms = R.run(tool, old, new)
        ok = rc == 1 and arms == sorted(arm.split())
        bad += not ok
        print('%-22s %-42s rc=%s red=%s want=%s %s' % (tool, name, rc, arms, sorted(arm.split()),
                                                      'RED as named' if ok else 'NOT AS NAMED'))
    print('row918_mutants: %d of %d red exactly their named arms' % (len(MUTANTS) - bad, len(MUTANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
