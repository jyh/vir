#!/usr/bin/env python3
"""row916_mutants.py — STATUS-vir row 916: each selftest arm of tools/back_edges.py, tools/chain_logs.py and
tools/cjson_x86_census.py goes RED on its mutant (the idiom law: a check is validated by its ability to fail).

usage: python3 -I tools/row916_mutants.py      (any cwd; rc 0 iff every mutant reds exactly the arms it names)
Each mutant is one exact text replacement (the anchor must occur once), run in memory with the tool's own path as __file__, so no
file is edited; the selftest's printed `SELFTEST FAIL <arm>:` lines are read."""
import contextlib
import io
import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
MUTANTS = [
    ('back_edges.py', 'M1 back edge read as k >= s', "back = [e for e in back if e[1] <= e[0]]",
     "back = [e for e in back if e[1] >= e[0]]", 'E1'),
    ('back_edges.py', 'M2 an ite\'s then-arm not walked', "    elif t == 'ite':\n        jumps(c[2], out)\n",
     "    elif t == 'ite':\n        pass\n", 'E2'),
    ('back_edges.py', 'M3 a variable tag not refused', "        if not (a[0] == 'pair' and a[1][0] == 'int'):\n            raise Refuse",
     "        if False:\n            raise Refuse", 'E3'),
    ('chain_logs.py', 'M4 the `..` range form dropped', r"RANGE = re.compile(r'bf-(\d+) ?(?:\.\.|…|–| to | through ) ?(?:bf-)?(\d+)')",
     r"RANGE = re.compile(r'bf-(\d+) ?(?:…|–| to | through ) ?(?:bf-)?(\d+)')", 'L2'),
    ('chain_logs.py', 'M5 the LATEST citing stage owns a log', "        for i, (name, cs) in enumerate(cited):",
     "        for i, (name, cs) in reversed(list(enumerate(cited))):", 'L1 L4'),   # it moves the rule L1 measures too
    ('chain_logs.py', 'M6 a number with no log counted', "        if not exists(n):\n", "        if False:\n", 'L3'),
    ('cjson_x86_census.py', 'M7 the population reads PRICED too', "    return DN.population() + [DN.entry(n) for n in X86_MUSL]",
     "    return DN.population() + [DN.entry(n) for n in X86_MUSL] + [r for r in CP.PRICED if r[0] != KEY]", 'C5'),
    ('cjson_x86_census.py', 'M8 the population is dn_x86_census\'s alone', "    return DN.population() + [DN.entry(n) for n in X86_MUSL]",
     "    return DN.population()", 'C4'),
    ('cjson_x86_census.py', 'M9 a cap read without its letE binding', "    if isinstance(o, tuple) and o and o[0] == 'var' and o[1] in env:",
     "    if False:", 'C6'),
    ('cjson_x86_census.py', 'M10 a probe load read as data', "PROBE = re.compile(r'^(?:mc\\d+_|mf\\d+_|pzl_)')",
     "PROBE = re.compile(r'^(?!)')", 'C6'),
]


def run(tool, old, new):
    path = os.path.join(HERE, tool)
    src = open(path, encoding='utf-8').read()
    if src.count(old) != 1:
        return None, 'ANCHOR COUNT %d' % src.count(old)
    m = types.ModuleType(tool[:-3] + '_mut')
    m.__file__ = path
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            exec(compile(src.replace(old, new), path, 'exec'), m.__dict__)
            rc = m.selftest()
    except Exception as e:
        return 'EXC', '%s: %s' % (type(e).__name__, e)
    arms = sorted({l.split()[2].rstrip(':') for l in buf.getvalue().splitlines()
                   if l.startswith('SELFTEST FAIL ') and not l.startswith('SELFTEST FAIL:')})
    return rc, arms


def main():
    bad = 0
    for tool, name, old, new, arm in MUTANTS:
        rc, arms = run(tool, old, new)
        ok = rc == 1 and arms == sorted(arm.split())
        bad += not ok
        print('%-22s %-42s rc=%s red=%s want=%s %s' % (tool, name, rc, arms, sorted(arm.split()),
                                                      'RED as named' if ok else 'NOT AS NAMED'))
    print('row916_mutants: %d of %d red exactly their named arms' % (len(MUTANTS) - bad, len(MUTANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
