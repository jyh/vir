#!/usr/bin/env python3
"""row924_mutants.py — STATUS-vir row 924 (RESULTS-CHAIN-LOGS-924): the two rule changes go RED BACKWARDS. Each mutant restores
the rule as it stood at the pin (one exact text replacement, run in memory by tools/row916_mutants.run with chain_logs' own path
as __file__; no file is edited). For each: the selftest arms it reds, then the report it gives, which reproduces the reading the
unchanged rule gave at cf653280 (PREDICTIONS-CHAIN-LOGS-924 Add. 1):
  M1 the unpadded log name: reds L3 only; `--chains 24` reads chain 24 as 0 attributed, 0 UNCITED, 35 ABSENT (CS2).
  M2 a wide range refuses the run: reds L2 only; `--chains 26` REFUSES on bf-196..456 (CS1 as pinned).

usage (from brownfield/): python3 -I object-NEXT887/row924/row924_mutants.py   (rc 0 iff each mutant reds exactly its arm)"""
import contextlib
import io
import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.join(os.path.dirname(os.path.dirname(HERE)), 'tools')
sys.path.insert(0, TOOLS)
import row916_mutants as R  # noqa: E402

M = [('M1 the unpadded log name (bf-%d.log)', "    return os.path.join(LOGS, 'bf-%03d.log' % n)\n",
      "    return os.path.join(LOGS, 'bf-%d.log' % n)\n", 'L3', 24),
     ('M2 a wide range refuses the run', "            if wide is not None:\n                wide.append((a, b))\n"
      "            continue   # a population or a typo, never a run (row 924)\n",
      "            raise Refuse('a range bf-%d..%d wider than 60 logs' % (a, b))\n", 'L2', 26)]


def report_under(old, new, k):
    """the mutated tool's report over the first k chains: its stdout lines, or the REFUSED line main() would print"""
    path = os.path.join(TOOLS, 'chain_logs.py')
    src = open(path, encoding='utf-8').read()
    m = types.ModuleType('chain_logs_mut')
    m.__file__ = path
    buf = io.StringIO()
    exec(compile(src.replace(old, new), path, 'exec'), m.__dict__)
    try:
        with contextlib.redirect_stdout(buf):
            m.report(k)
    except m.Refuse as e:
        return ['REFUSED: %s' % e]
    return buf.getvalue().splitlines()


def main():
    bad = 0
    for name, old, new, arm, k in M:
        rc, arms = R.run('chain_logs.py', old, new)
        ok = rc == 1 and arms == [arm]
        bad += not ok
        print('chain_logs.py  %-40s rc=%s red=%s want=%s %s' % (name, rc, arms, [arm], 'RED as named' if ok else 'NOT AS NAMED'))
        out = report_under(old, new, k)
        if out[:1] and out[0].startswith('REFUSED'):
            print('  --chains %d: %s' % (k, out[0]))
        else:
            heads = [l for l in out if l.startswith('== ')]
            print('  --chains %d: %d sections; last: %s' % (k, len(heads), heads[-1] if heads else '-'))
    print('row924_mutants: %d of %d red exactly their named arms' % (len(M) - bad, len(M)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
