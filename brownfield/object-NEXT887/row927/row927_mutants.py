#!/usr/bin/env python3
"""row927_mutants.py — STATUS-vir row 927 (PREDICTIONS-CHAIN-LOGS-927 TL10): the tiered reading's clauses go RED on their
mutants, each one exact text replacement run in memory by tools/row916_mutants.run (no file is edited):
  T1 every citation tier 1 (the tier is never read): reds L4 only (the plant reads 3·2·0 under add).
  T2 tier 2 dropped, an EXCLUSION: reds L4 only (36 logs go UNCITED; c-ares whole's span start bf-696 is tier 2 alone).
  T3 addendum-section pieces lost: reds L2 and L4 (the pieces no longer cite what the whole text cites).
Then the anchor census: every older mutant's text (row916 M4-M6, row918 M11, row924 M1-M2) occurs exactly once.

usage (from brownfield/): python3 -I -B object-NEXT887/row927/row927_mutants.py   (rc 0 iff all hold)"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(BF, 'tools'))
sys.path.insert(0, os.path.join(BF, 'object-NEXT887', 'row924'))
sys.dont_write_bytecode = True
import row916_mutants as R  # noqa: E402
import row918_mutants as R18  # noqa: E402
import row924_mutants as R24  # noqa: E402

T = [('T1 every citation tier 1', "            (t2 if tier_of(kind, tiers) == 2 else t1).update(cites(p, rng))\n",
      "            t1.update(cites(p, rng))\n", ['L4']),
     ('T2 tier 2 dropped (an exclusion)',
      "        cited = cited + [(name, t2) for (name, _), (_, t2) in zip(stages, split)]\n",
      "        cited = cited + []\n", ['L4']),
     ('T3 addendum-section pieces lost', "        if section:\n            out.append((i, section[0], line))\n            continue\n",
      "        if section:\n            continue\n", ['L2', 'L4'])]


def main():
    bad = 0
    for name, old, new, want in T:
        rc, arms = R.run('chain_logs.py', old, new)
        ok = rc == 1 and arms == want
        bad += not ok
        print('chain_logs.py  %-36s rc=%s red=%s want=%s %s' % (name, rc, arms, want, 'RED as named' if ok else 'NOT AS NAMED'))
    src = open(os.path.join(BF, 'tools', 'chain_logs.py'), encoding='utf-8').read()
    older = [(n, o) for tool, n, o, _, _ in R.MUTANTS if tool == 'chain_logs.py'] + \
            [(n, o) for tool, n, o, _, _ in R18.MUTANTS if tool == 'chain_logs.py'] + [(n, o) for n, o, _, _, _ in R24.M]
    for n, o in older:
        c = src.count(o)
        bad += c != 1
        print('anchor %-44s occurs %d' % (n, c))
    print('row927_mutants: %d of %d hold (%d mutants, %d older anchors)' % (len(T) + len(older) - bad, len(T) + len(older),
                                                                           len(T), len(older)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
