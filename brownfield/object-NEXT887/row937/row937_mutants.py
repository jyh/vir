#!/usr/bin/env python3
"""row937_mutants.py — STATUS-vir row 937 (PREDICTIONS-CHAIN-LOGS-937 PH2): the rule goes RED BACKWARDS. M1 restores the old
`ONE` (one exact text replacement, executed in memory with chain_logs' own path as __file__; no file is edited). It must red
selftest L2 only, and it reads PREDICTIONS-T-LAYER.md as {0, 26, 27, 28}; the tool as committed reads {26, 27, 28}.

usage (from brownfield/): python3 -I -B object-NEXT887/row937/row937_mutants.py   (rc 0 iff M1 reds exactly L2 and the reads differ
as stated)"""
import contextlib
import io
import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
PATH = os.path.join(ROOT, 'tools', 'chain_logs.py')
NEW = "ONE = re.compile(r'bf-(\\d+)(?![0-9A-Za-z_])')\n"
OLD = "ONE = re.compile(r'bf-(\\d+)')\n"
PAGE = 'PREDICTIONS-T-LAYER.md'


def load(old, new):
    src = open(PATH, encoding='utf-8').read()
    if src.count(old) != 1:
        raise SystemExit('row937_mutants: the text to replace occurs %d times, not once' % src.count(old))
    m = types.ModuleType('chain_logs_m')
    m.__file__ = PATH
    exec(compile(src.replace(old, new), PATH, 'exec'), m.__dict__)
    return m


def selftest_arms(m):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = m.selftest()
    out = buf.getvalue().splitlines()
    arms = sorted({l[len('SELFTEST FAIL '):].split(':')[0] for l in out if l.startswith('SELFTEST FAIL L')})
    return rc, arms, out[-1] if out else ''


def main():
    text = open(os.path.join(ROOT, PAGE), encoding='utf-8').read()
    fixed = load(NEW, NEW)
    mut = load(NEW, OLD)
    rc_f, arms_f, last_f = selftest_arms(fixed)
    rc_m, arms_m, last_m = selftest_arms(mut)
    rf, rm = sorted(fixed.cites(text)), sorted(mut.cites(text))
    print('fixed:  selftest rc %d [%s]; %s cites %s' % (rc_f, last_f, PAGE, rf))
    print('M1 the old ONE:  selftest rc %d [%s], reds %s; %s cites %s' % (rc_m, last_m, ','.join(arms_m) or '-', PAGE, rm))
    ok = rc_f == 0 and arms_m == ['L2'] and rf == [26, 27, 28] and rm == [0, 26, 27, 28]
    print('row937_mutants: %s' % ('M1 reds L2 only and reads the 0 back' if ok else 'NOT AS STATED'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
