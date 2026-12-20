#!/usr/bin/env python3
"""cited_reds.py LOG...: the controls of km/cited.py. Each control changes one thing, in a copy of one LOG or of one Lean file, and runs cited.py in a
mirror of this tree in a temporary directory (links to the tree, copies where a file is changed); it must see the exit code it expects, and the clean run 0.
Each control must also see exactly one line of what is wrong, and that line must hold the reason that the control names.
The changes to the lines that end a log (its exit, its count, its S4-KM line) are made to each LOG in turn, so a cited.py that reads only one log fails
them (a second read of #173). The answers changed must be there to change: K7.pays answered by two LOGs at least, so that read first and read last differ,
and S4At.router_back, a theorem of RouterAt.lean, by one.
Prints, per control: its name, the code expected, the code seen, cited.py's verdict line and what it found wrong. Exit 0 iff every control sees what it expects.
CITED, if set, is the cited.py to try instead of the one beside this file (to run the controls against an older one)."""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
T = os.path.dirname(HERE)
CITED = os.environ.get('CITED', os.path.join(HERE, 'cited.py'))
logs = sys.argv[1:]
assert logs, __doc__
texts0 = [open(p, encoding='utf-8').read() for p in logs]
PAYS = r"^('K7\.pays' depends on axioms: \[propext, )"
BACK = r"^('S4At\.router_back' depends on axioms: \[propext, )"
answered = lambda pat: sum(bool(re.search(pat, t, flags=re.M)) for t in texts0)
assert answered(PAYS) >= 2, 'K7.pays must be answered by two logs at least'
assert answered(BACK) >= 1, 'S4At.router_back must be answered by a log'
first_pays = next(i for i, t in enumerate(texts0) if re.search(PAYS, t, flags=re.M))
first_back = next(i for i, t in enumerate(texts0) if re.search(BACK, t, flags=re.M))
# the build tool's form of an answer, `info: FILE:L:C: 'name' depends on axioms: [...]`: its prefix read from a committed log, not typed (a read of #174, F7)
INFO_LOG = 'l3/logs/row661-red-001.log'
INFO = re.search(r"^(info: \S+:\d+:\d+: )'\S+' depends on axioms",
                 subprocess.run(['git', '-C', T, 'show', f'HEAD:{INFO_LOG}'], capture_output=True, text=True, check=True).stdout, flags=re.M)[1]


def sub(pat, rep):
    """A change that must hit exactly one line."""
    def f(t):
        u, n = re.subn(pat, rep, t, flags=re.M)
        assert n == 1, (pat, n)
        return u
    return f


NOLOG = 'log without saltbuild EXIT=0 as its only exit: '
NOERR = 'log without saltbuild COUNTS err=0 as its only count: '
NOKM = 'log without the S4-KM line that reads true'
ENDS = [  # a change to the lines that end a log, made to each log in turn
    ('saltbuild EXIT=1', sub(r'^saltbuild EXIT=0$', 'saltbuild EXIT=1'), NOLOG),
    ('saltbuild COUNTS err=7', sub(r'^saltbuild COUNTS err=0 ', 'saltbuild COUNTS err=7 '), NOERR),
    ('S4-KM reads false', sub(r'^(S4-KM .*: )true$', r'\1false'), NOKM),
    ('S4-KM line removed', sub(r'^S4-KM .*\n', ''), NOKM),
    ('EXIT=1 beside EXIT=0', sub(r'^(saltbuild EXIT=0)$', 'saltbuild EXIT=1\n\\1'), NOLOG),
    ('err=7 beside err=0', sub(r'^(saltbuild COUNTS err=0 .*)$', 'saltbuild COUNTS err=7 (added)\n\\1'), NOERR),
    ('S4-KM false before true', sub(r'^(S4-KM .*: )true$', '\\1false\n\\1true'), NOKM),
    ('S4-KM false after true', sub(r'^(S4-KM .*: )true$', '\\1true\n\\1false'), NOKM),
]
# name, {log index: change}, {Lean file: change}, read the changed log last (else in order), the code expected, the line cited.py must print (None: none)
CONTROLS = [
    ('clean', {}, {}, False, 0, None),
    ('sorryAx on K7.pays, read first', {first_pays: sub(PAYS, r'\1sorryAx, ')}, {}, False, 1, "'sorryAx']: K7.pays"),
    ('sorryAx on K7.pays, read last', {first_pays: sub(PAYS, r'\1sorryAx, ')}, {}, True, 1, "'sorryAx']: K7.pays"),
    ('the answer for K7.pays removed from every log', 'drop-pays', {}, False, 1, 'no answer in the logs: K7.pays '),
    ('sorryAx on S4At.router_back, a theorem of RouterAt.lean', {first_back: sub(BACK, r'\1sorryAx, ')}, {}, False, 1,
     "'sorryAx']: S4At.router_back"),
    *((f'{name}, log {i + 1}', {i: f}, {}, False, 1, why) for name, f, why in ENDS for i in range(len(logs))),
    # an answer that the reading does not take: before, another log's answer to the same name hid it (a second read of #173)
    ('the answer for K7.pays wrapped before its list', {first_pays: sub(r"^'K7\.pays' depends on axioms: \[propext, ",
                                                                          "'K7.pays' depends on axioms:\n[propext, sorryAx, ")}, {}, False, 1,
     'answers not in the form read: 1 in '),
    ('the answer for K7.pays with its list unclosed', {first_pays: sub(r"^('K7\.pays' depends on axioms: \[[^\]]*)\]", r'\1, sorryAx')}, {}, False, 1,
     'answers not in the form read: 1 in '),
    # the same in the build tool's form, with a fourth axiom: before, it was not read and another log answered the name (a read of #174, F7)
    ('the answer for K7.pays in the form info: FILE:L:C:, with sorryAx', {first_pays: sub(PAYS, lambda m: INFO + m[1] + 'sorryAx, ')}, {}, False, 1,
     'answers not in the form read: 1 in '),
    # broken between `depends on` and `axioms`: refused at 9ce2ba77, passed at 0da6424e (its round-2 read, a NOTE)
    ('the answer for K7.pays broken after depends on, with sorryAx', {first_pays: sub(r"^'K7\.pays' depends on axioms: \[propext, ",
                                                                                    "'K7.pays' depends on\naxioms: [propext, sorryAx, ")}, {}, False, 1,
     'answers not in the form read: 1 in '),
    # the Lean files: a cited theorem without its #print axioms line
    ('no #print axioms for K7.pays in km/Audit.lean', {}, {'km/Audit.lean': sub(r'^#print axioms K7\.pays\n', '')}, False, 1, 'no print: K7.pays '),
    ('no #print axioms for S4At.router_back in RouterAt.lean', {}, {'s4/RouterAt.lean': sub(r'^#print axioms S4At\.router_back\n', '')}, False, 1,
     'no print: S4At.router_back '),
    ('router_back declared noncomputable, its print removed', {},
     {'s4/RouterAt.lean': lambda t: sub(r'^theorem router_back ', 'noncomputable theorem router_back ')(sub(r'^#print axioms S4At\.router_back\n', '')(t))},
     False, 1, 'no print: S4At.router_back '),
]


def mirror(d, edits):
    """The tree, as links, with a copy of cited.py and of each changed Lean file."""
    root = tempfile.mkdtemp(dir=d)
    changed_dirs = {'km'} | {e.split('/')[0] for e in edits}
    for e in os.listdir(T):
        if e not in changed_dirs:
            os.symlink(os.path.join(T, e), os.path.join(root, e))
    for top in changed_dirs:
        os.mkdir(os.path.join(root, top))
        for e in os.listdir(os.path.join(T, top)):
            rel = f'{top}/{e}'
            if rel in edits:
                open(os.path.join(root, rel), 'w', encoding='utf-8').write(edits[rel](open(os.path.join(T, rel), encoding='utf-8').read()))
            elif rel != 'km/cited.py':
                os.symlink(os.path.join(T, rel), os.path.join(root, rel))
    shutil.copy(CITED, os.path.join(root, 'km/cited.py'))
    return root


bad = 0
with tempfile.TemporaryDirectory() as d:
    for name, change, edits, last, want, why in CONTROLS:
        texts = list(texts0)
        if change == 'drop-pays':
            texts = [re.sub(r"^'K7\.pays' .*\n", '', t, flags=re.M) for t in texts]
        else:
            for i, f in change.items():
                texts[i] = f(texts[i])
        root = mirror(d, edits)
        paths = []
        for i, t in enumerate(texts):
            q = os.path.join(root, f'{i}-{os.path.basename(logs[i])}')
            open(q, 'w', encoding='utf-8').write(t)
            paths.append(q)
        if last:
            k = next(iter(change))
            paths = paths[:k] + paths[k + 1:] + [paths[k]]
        r = subprocess.run([sys.executable, '-I', os.path.join(root, 'km/cited.py'), *paths], capture_output=True, text=True)
        verdict = r.stdout.splitlines()[0] if r.stdout else r.stderr.strip().splitlines()[-1:]
        wrong = r.stdout.splitlines()[1:]
        ok = r.returncode == want and (len(wrong) == 0 if why is None else len(wrong) == 1 and why in wrong[0])
        bad += not ok
        print(f'{"ok  " if ok else "MISS"} {name}: want {want}, saw {r.returncode}: {verdict}', *(x.strip().replace(root + os.sep, '') for x in wrong), sep='\n     ')
print(f'cited_reds: {len(CONTROLS)} controls, {len(CONTROLS) - bad} as expected')
sys.exit(1 if bad else 0)
