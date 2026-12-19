#!/usr/bin/env python3
"""cited_reds.py LOG...: the controls of km/cited.py, on copies of the LOGs in a temporary directory. Each control changes one thing in a copy of the
FIRST log, runs cited.py over the copies (in the order the control names) and must see the exit code it expects; the clean run must see 0.
Each control must also see exactly one line of what is wrong, and that line must hold the reason that the control names.
Prints, per control: its name, the code expected, the code seen, cited.py's verdict line and what it found wrong. Exit 0 iff every control sees what it expects.
The first log must be the one of km/Audit.lean (it answers for K7.pays and has the line S4-KM)."""
import os, re, subprocess, sys, tempfile
CITED = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cited.py')
logs = sys.argv[1:]
assert logs, __doc__


def sub(pat, rep):
    """A change to the first log that must hit exactly one line."""
    def f(t):
        u, n = re.subn(pat, rep, t, flags=re.M)
        assert n == 1, (pat, n)
        return u
    return f


CONTROLS = [  # name, change to the first log, read it last (else first), the code expected, the line cited.py must print (None: none)
    ('clean', None, False, 0, None),
    ('sorryAx on K7.pays, read first', sub(r"^('K7\.pays' depends on axioms: \[propext, )", r'\1sorryAx, '), False, 1, "'sorryAx']: K7.pays"),
    ('sorryAx on K7.pays, read last', sub(r"^('K7\.pays' depends on axioms: \[propext, )", r'\1sorryAx, '), True, 1, "'sorryAx']: K7.pays"),
    ('the answer for K7.pays removed from every log', 'drop-pays', False, 1, 'no answer in the logs: K7.pays '),
    ('saltbuild EXIT=1', sub(r'^saltbuild EXIT=0$', 'saltbuild EXIT=1'), False, 1, 'log without saltbuild EXIT=0 as its only exit: '),
    ('saltbuild COUNTS err=7', sub(r'^saltbuild COUNTS err=0 ', 'saltbuild COUNTS err=7 '), False, 1, 'log without saltbuild COUNTS err=0 as its only count: '),
    ('S4-KM reads false', sub(r'^(S4-KM .*: )true$', r'\1false'), False, 1, 'log without the S4-KM line that reads true'),
    ('S4-KM line removed', sub(r'^S4-KM .*\n', ''), False, 1, 'log without the S4-KM line that reads true'),
    # a bad line beside the good one (a non-author read of #173, N5)
    ('EXIT=1 beside EXIT=0', sub(r'^(saltbuild EXIT=0)$', 'saltbuild EXIT=1\n\\1'), False, 1, 'log without saltbuild EXIT=0 as its only exit: '),
    ('err=7 beside err=0', sub(r'^(saltbuild COUNTS err=0 .*)$', 'saltbuild COUNTS err=7 (added)\n\\1'), False, 1,
     'log without saltbuild COUNTS err=0 as its only count: '),
    ('S4-KM false before true', sub(r'^(S4-KM .*: )true$', '\\1false\n\\1true'), False, 1, 'log without the S4-KM line that reads true'),
    ('S4-KM false after true', sub(r'^(S4-KM .*: )true$', '\\1true\n\\1false'), False, 1, 'log without the S4-KM line that reads true'),
]
bad = 0
with tempfile.TemporaryDirectory() as d:
    for name, change, last, want, why in CONTROLS:
        texts = [open(p, encoding='utf-8').read() for p in logs]
        if change == 'drop-pays':
            texts = [re.sub(r"^'K7\.pays' .*\n", '', t, flags=re.M) for t in texts]
        elif change:
            texts[0] = change(texts[0])
        paths = []
        for i, t in enumerate(texts):
            q = os.path.join(d, f'{i}-{os.path.basename(logs[i])}')
            open(q, 'w', encoding='utf-8').write(t)
            paths.append(q)
        if last:
            paths = paths[1:] + paths[:1]
        r = subprocess.run([sys.executable, CITED, *paths], capture_output=True, text=True)
        verdict = r.stdout.splitlines()[0] if r.stdout else r.stderr.strip().splitlines()[-1:]
        wrong = r.stdout.splitlines()[1:]
        ok = r.returncode == want and (len(wrong) == 0 if why is None else len(wrong) == 1 and why in wrong[0])
        bad += not ok
        print(f'{"ok  " if ok else "MISS"} {name}: want {want}, saw {r.returncode}: {verdict}', *(x.strip().replace(d + os.sep, '') for x in wrong), sep='\n     ')
print(f'cited_reds: {len(CONTROLS)} controls, {len(CONTROLS) - bad} as expected')
sys.exit(1 if bad else 0)
