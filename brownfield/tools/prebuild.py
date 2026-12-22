#!/usr/bin/env python3
"""prebuild.py: row 1078: what can be known about a build before it waits for the lock.

usage: python3 -I -B tools/prebuild.py NAME FILE...      (any cwd) NAME: the log's name, bf-1433; FILE: every Lean file that this build judges for the first time      about 15 s
       python3 -I -B tools/prebuild.py --selftest        about 15 s

bf-1429 waited for the lock and died of three names that were opened from one namespace and stand in another (`stR`, `layU`, `layU_ok`); tools/open_census.py finds them in a second, and nobody had run it.
Four checks, side by side:
  log        logs/NAME.log is not there (logged-build.sh refuses a taken name too, but says so only when it is called)
  names      tools/open_census.py on the files: 0 findings
  generated  tools/check_generated.py: every generated file is what its generator writes, and no compare mode is unlisted
  twice      tools/olean_twice.py on the files: no two of the modules that a file imports declare one name in a way that Lean refuses (bf-1426)
Each has ONE good verdict, its rc and its last line together; anything else (a finding, a crash, a tool that says nothing) is printed and refused.
Exit 0 iff all four are good, 1 if one is not, 2 on a usage error.
LIMITS: it does not elaborate anything. A name that Lean core or mathlib has, a `decide` over a variable (bf-1430), a stale import and a proof that is wrong all pass. A file that imports nothing of these projects (Lean or mathlib alone) is refused by `twice`, which has then read no module; it has nothing to find there. It is not wired into logged-build.sh: run it by hand.
"""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

TOOLS = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(TOOLS)
LOGS = os.path.join(BF, 'logs')
PY = [sys.executable, '-I', '-B']
CENSUS = PY + [os.path.join(TOOLS, 'open_census.py')]
GENERATED = PY + [os.path.join(TOOLS, 'check_generated.py')]
TWICE = PY + [os.path.join(TOOLS, 'olean_twice.py')]
FOUND = re.compile(r'^  (COLLIDES|SHADOWED|REDECLARED)  ')


def call(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=BF)
    return r.returncode, r.stdout.rstrip('\n').split('\n'), r.stderr.strip().split('\n')[-1]


def log(name, files):
    p = os.path.join(LOGS, name + '.log')
    if not os.path.lexists(p):
        return True, ['%s.log is free' % name]
    m = re.fullmatch(r'(.*?)(\d+)', name)
    n = int(m.group(2)) if m else 0
    while m and os.path.lexists(os.path.join(LOGS, '%s%d.log' % (m.group(1), n))):
        n += 1
    return False, ['%s.log is TAKEN%s' % (name, '; the next free one is %s%d' % (m.group(1), n) if m else '')]


def names(name, files):
    rc, out, err = call(CENSUS + files)
    good = rc == 0 and out[-1].startswith('open_census: 0 finding(s) over %d file(s); ' % len(files))
    return good, [l.strip() for l in out if FOUND.match(l)] + ([] if good else ['rc %d: %s' % (rc, (out[-1] or err)[:90])]) if not good else ['0 findings in %d file(s)' % len(files)]


def generated(name, files):
    rc, out, err = call(GENERATED)
    m = re.fullmatch(r'modes (\d+) \+ diffs (\d+): 0 not rc 0', out[-1])
    good = rc == 0 and m is not None and int(m.group(1)) > 0
    return good, ['%s compare modes and %s diffs are fresh' % m.groups()] if good else [l for l in out if 'rc=0' not in l][-6:] + ['rc %d %s' % (rc, err[:200])]


def twice(name, files):
    rc, out, err = call(TWICE + files)
    m = re.fullmatch(r'olean_twice: 0 refused over %d file\(s\); (\d+) modules read, (.*)' % len(files), out[-1])
    good = rc == 0 and m is not None and int(m.group(1)) > 0
    return good, ['no name twice in %s modules (%s)' % m.groups()] if good else [l.strip() for l in out if l.startswith('  ')] + ['rc %d: %s' % (rc, (out[-1] or err)[:90])]


def run(name, files):
    checks = (log, names, generated, twice)
    with ThreadPoolExecutor(len(checks)) as ex:
        got = list(ex.map(lambda c: c(name, files), checks))
    for c, (good, lines) in zip(checks, got):
        print('%-10s %s  %s' % (c.__name__, 'ok     ' if good else 'REFUSED', '\n'.join(lines).replace('\n', '\n' + ' ' * 20)))
    bad = [c.__name__ for c, (good, _) in zip(checks, got) if not good]
    print('PREBUILD-END %s' % ('ok' if not bad else 'REFUSED: ' + ' '.join(bad)))
    return 1 if bad else 0


def main(argv):
    if argv[1:] == ['--selftest']:
        return selftest()
    if len(argv) < 3 or not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*', argv[1]):
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        return 2
    files = [os.path.abspath(f) for f in argv[2:]]
    for f in files:
        if not (f.endswith('.lean') and os.path.isfile(f)):
            print('prebuild: not a Lean file that is there: %s' % os.path.basename(f), file=sys.stderr)
            return 2
    return run(argv[1], files)


def selftest():
    import contextlib
    import io
    global CENSUS, GENERATED, LOGS, TWICE
    real, fresh = (CENSUS, GENERATED, LOGS, TWICE), PY + ['-c', 'print("modes 1 + diffs 0: 0 not rc 0")']
    arms = []

    def out(*args, census=None, gen=fresh, two=None):
        global CENSUS, GENERATED, TWICE
        CENSUS, GENERATED, TWICE = census or real[0], gen, two or real[3]
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
                rc = main(['prebuild.py', *args])
        finally:
            CENSUS, GENERATED, TWICE = real[0], real[1], real[3]
        return rc, buf.getvalue()
    src = os.path.join(BF, 'Brownfield', 'S2B', 'RanUv.lean')
    with tempfile.TemporaryDirectory(prefix='prebuild_selftest_') as d:
        LOGS = os.path.join(d, 'logs')
        os.mkdir(LOGS)
        for n in ('bf-7', 'bf-12', 'bf-13', 'bf-2002'):
            open(os.path.join(LOGS, n + '.log'), 'x').close()
        with open(src, encoding='utf-8') as f:
            s = f.read()
        old, new = ' fr ua Called ', ' fr ua layU layU_ok stR Called '
        assert s.count(old) == 1 and s.count('Brownfield.S2BRanV') > 1, 'REFUSED: RanUv.lean is not what the plant is made from'
        plant, clean = os.path.join(d, 'Plant.lean'), os.path.join(d, 'Clean.lean')
        own = s.replace('Brownfield.S2BRanV', 'Brownfield.S2BRanVPlant')
        for p, t in ((plant, own.replace(old, new)), (clean, own)):
            with open(p, 'x', encoding='utf-8') as f:
                f.write(t)
        rc, o = out('bf-14', clean)
        arms.append(('S1 a free name and a clean file: rc 0', rc == 0 and o.endswith('PREBUILD-END ok\n')))
        rc, o = out('bf-14', plant)
        arms.append(("S2 RED: the names of bf-1429 put back: all three are named, and `names` alone refuses", rc == 1 and all('SHADOWED  %s (' % n in o for n in ('stR', 'layU', 'layU_ok')) and o.endswith('REFUSED: names\n')))
        rc, o = out('bf-12', clean)
        arms.append(('S3 RED: a taken log, and the next number', rc == 1 and 'the next free one is bf-14' in o and o.endswith('REFUSED: log\n')))
        rc, o = out('bf-14', clean, gen=PY + ['-c', 'print("x STALE rc=1"); print("modes 1 + diffs 0: 1 not rc 0"); raise SystemExit(1)'])
        arms.append(('S4 RED: a stale generated file, named', rc == 1 and 'x STALE' in o and o.endswith('REFUSED: generated\n')))
        rc, o = out('bf-14', clean, census=PY + ['-c', 'pass'], gen=PY + ['-c', 'pass'], two=PY + ['-c', 'pass'])
        arms.append(('S5 RED: tools that say nothing and return 0', rc == 1 and o.endswith('REFUSED: names generated twice\n')))
        rc, o = out('bf-14', clean, census=PY + ['-c', 'raise ValueError("boom")'])
        arms.append(('S6 RED: a census that crashes', rc == 1 and 'boom' in o and o.endswith('REFUSED: names\n')))
        rc, o = out('bf-14', clean, census=PY + ['-c', 'print("open_census: 0 finding(s) over 2 file(s); ")'])
        arms.append(('S7 RED: a census of another number of files', rc == 1 and o.endswith('REFUSED: names\n')))
        arms.append(('S8 usage: no file, a file that is not there, a path for a name: rc 2', [out(*a)[0] for a in (('bf-13',), ('bf-13', os.path.join(d, 'No.lean')), ('logs/bf-13', clean))] == [2, 2, 2]))
        pair = os.path.join(d, 'Pair.lean')
        with open(pair, 'x', encoding='utf-8') as f:
            f.write('import Brownfield.S2B.TypedEj\nimport Brownfield.S2B.TypedWj\n')
        rc, o = out('bf-14', pair)
        arms.append(('S10 RED: two imports that define one name, as in bf-1426: named, and `twice` alone refuses', rc == 1 and 'TWICE  Pair.lean: ' in o and o.endswith('REFUSED: twice\n')))
        rc, o = out('bf-14', clean, two=PY + ['-c', 'print("olean_twice: 0 refused over 1 file(s); 0 modules read, ")'])
        arms.append(('S11 RED: a reading of no module', rc == 1 and o.endswith('REFUSED: twice\n')))
    LOGS = real[2]
    good, lines = generated('', [])
    arms.append(('S9 the real check_generated.py is read: %s' % lines[0], good))
    for label, good in arms:
        print('  %s %s' % ('PASS' if good else 'FAIL', label))
    n = sum(g for _, g in arms)
    print('prebuild selftest: %d/%d' % (n, len(arms)))
    return 0 if n == len(arms) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
