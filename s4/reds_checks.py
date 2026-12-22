#!/usr/bin/env python3
"""reds_checks.py: the controls of reds_at.py (both files) and reds_time.py, without Lean. SALTBUILD is a stand-in (this file, called with --stub) that
reads the file of copies the script wrote and answers as a build would, with the errors where the script's own table records them, an axiom line for
each `#print axioms`, the S4-KM line and the exit line. Each control then changes one thing in that answer, and the script must exit as expected:
0 for the answer as it should be, 1 for each change, 2 for an ID that is not a control. A second read of #173 found that the scripts passed these.
With --backward the same controls run against the scripts at 3a29c234 (master after #173), in a mirror of s4/, and the changes that they passed
(exit 0) are printed; the run exits 0 iff those are exactly the ones listed in BACKWARD below. With --at REV the controls run, as without it, against the
scripts at REV (to show them red against an earlier version).
The stand-in prints what Lean prints (a non-author read of #174 found it printing a `sorry` warning in a form Lean never prints): each message is read
from a committed log, and the kernel's two limit texts, which no committed log holds, from the source of the toolchain that k7/ pins
(src/lean/Lean/Message.lean under ELAN_HOME, default ~/.elan)."""
import os, re, shutil, subprocess, sys, tempfile

S4 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(S4)
KM = 'S4-KM the code form VIRC.WCode.mop is in this compiler: true'
POS = r'^(?:(?:error|warning|info): )?\S+?:\d+:\d+: (?:(?:error|warning|info)\b[^:]*: )?'


def committed(path, pat, n=1):
    """n lines from the first that matches pat, in a committed file of this tree (the working copy, else git's: a sparse checkout has it too)."""
    try:
        t = open(os.path.join(ROOT, path), encoding='utf-8').read()
    except FileNotFoundError:
        t = subprocess.run(['git', '-C', ROOT, 'show', f'HEAD:{path}'], capture_output=True, text=True, check=True).stdout
    t = t.split('\n')
    i = next(i for i, l in enumerate(t) if re.search(pat, l))
    return t[i:i + n]


def kernel_text(name):
    """The kernel's text for a limit, from the toolchain's own source."""
    tc = open(os.path.join(ROOT, 'k7', 'lean-toolchain'), encoding='utf-8').read().strip().replace('/', '--').replace(':', '---')
    src = os.path.join(os.environ.get('ELAN_HOME', os.path.expanduser('~/.elan')), 'toolchains', tc, 'src', 'lean', 'Lean', 'Message.lean')
    return re.search(rf'\| {name} +=> "([^"]*)"', open(src, encoding='utf-8').read())[1]


def texts():
    """What the stand-in prints, each from where Lean itself printed it; a message without its position, or a whole line where the position matters."""
    nested = committed('deflate/logs/df-070.log', r'failed with a nested error:$', 2)
    return {
        'sorry': re.sub(POS, '', committed('lean/repro/audit-control-003.log', r': warning: declaration uses ')[0]),
        'limit': [nested[1]],                                                             # (deterministic) timeout, the elaborator's
        'limit-kernel': [kernel_text('deterministicTimeout')],
        'limit-memory': [kernel_text('excessiveMemory')],
        'limit-steps': [re.sub(POS, '', committed('deflate/logs/df-119.log', r'maximum number of steps exceeded')[0])],
        'limit-2line': [re.sub(POS, '', nested[0]), nested[1]],                          # the limit on the second line of the error
        # the limit after a line that starts like the end of a message (a round-2 read of #174, a NOTE): those middle lines are made up,
        # as the reader's were; no committed log has one
        'limit-after-quote': [re.sub(POS, '', nested[0]), "'x' is the name of the term above", nested[1]],
        'limit-after-info': [re.sub(POS, '', nested[0]), 'info about the goal follows', nested[1]],
        'limit-after-warning': [re.sub(POS, '', nested[0]), 'warning signs in the goal follow', nested[1]],
        # the limit after a line that BEGINS as an axiom answer and is not one (a non-author read of #175, F1): made up, as the reader's was
        'limit-after-answerlike': [re.sub(POS, '', nested[0]), "'K7.x' depends on axioms because of the term above", nested[1]],
        'limit-after-noaxiomslike': [re.sub(POS, '', nested[0]), "'K7.x' does not depend on any axioms, nor on the term above", nested[1]],
        # a whole answer's first words with a limit's text after its `]` on the same line (#176's NOTE): made up; at 16781db1 none of the
        # 18,705 answers that begin a line of the tracked *.log files has text after the `]`
        'limit-after-answertail': [re.sub(POS, '', nested[0]), "'K7.x' depends on axioms: [propext] " + nested[1]],
        # the same with a second `]` at the end of the line; with a comma in the list and no `]`; with neither (#179's read, LOW 1: three
        # weaker forms of the stop passed every control; each now misses some of these): made up, as the reader's were
        'limit-after-answertail2': [re.sub(POS, '', nested[0]), "'K7.x' depends on axioms: [propext] " + nested[1] + ' [x]'],
        'limit-after-answercomma': [re.sub(POS, '', nested[0]), "'K7.x' depends on axioms: [propext, " + nested[1]],
        'limit-after-answeropen': [re.sub(POS, '', nested[0]), "'K7.x' depends on axioms: [propext " + nested[1]],
        # a line that is `info:` alone, or `info:` and a tab (#175's read, F2): not a message, so the limit after it is read (fail-closed)
        'limit-after-infocolon': [re.sub(POS, '', nested[0]), 'info:', nested[1]],
        'limit-after-infotab': [re.sub(POS, '', nested[0]), 'info:\tthe goal follows', nested[1]],
        'outside-file': committed('lean/repro/audit-control-001.log', r'^\S+:\d+:\d+: error')[0],   # an error positioned in another file
        'outside-nopos': committed('deflate/logs/df-030.log', r'^error: Lean exited with code')[0],  # an error with no position
    }


def stub(path):
    """The stand-in for the build: the answer to the file of copies at path, changed as REDS_STUB says."""
    sys.path.insert(0, os.environ['REDS_S4'])
    mode, text = os.environ['REDS_STUB'], open(path, encoding='utf-8').read()
    lines = text.split('\n')
    if os.path.basename(path) == 'TimeReds.lean':
        import reds_time as M
        table = {rid: (w if isinstance(w, list) else []) for rid, (_, _, w) in M.RED.items()}
        ns = r'namespace K7\.(\w+)$'
    else:
        import reds_at as M
        table = {rid: sorted(v[1]) for rid, v in {**M.RED, **M.RED_D}.items()}
        ns = r'namespace (?:S4At|S4D)(\w+)$'
    starts = [(i, m[1]) for i, l in enumerate(lines) if (m := re.match(ns, l))] + [(len(lines), None)]
    errs, ax, first = [], [], None
    for (a, rid), (b, _) in zip(starts, starts[1:]):
        for d in table[rid]:
            j = next((j for j in range(a, b) if re.match(rf'(theorem|def|abbrev|elab) {d}\b', lines[j])), None)
            if j is None:
                sys.exit(f'stub: no line for {rid} {d}')
            errs.append(f'{path}:{j + 1}:4: error: omega could not prove the goal:')
        for j in range(a, b):
            if m := re.match(r'#print axioms (\w+)', lines[j]):
                ax.append((rid, f"'K7.{rid}.{m[1]}' depends on axioms: [propext, {'sorryAx, ' if table[rid] else ''}Classical.choice, Quot.sound]"))
            if first is None and re.match(r'(theorem|def) ', lines[j]):
                first = j + 1
    exit_line = f'saltbuild EXIT={1 if errs else 0}'
    T = texts()
    if mode.startswith('limit'):
        errs[0] = errs[0].replace('omega could not prove the goal:', '\n'.join(T[mode]))
    if mode == 'outside':
        errs.append(f'{path}:1:0: error: unknown module prefix')
    if mode in ('outside-file', 'outside-nopos'):
        errs.append(T[mode])
    inside = re.search(r':(\d+):\d+: error', errs[0])[1] if errs else '1'   # a line inside the copies: the line test must not catch it
    if mode == 'outside-samebase':      # the copies' file name in another directory (#175's read, F6)
        errs.append(f'/elsewhere/{os.path.basename(path)}:{inside}:0: error: unknown module prefix')
    if mode == 'outside-prefixed':      # a longer name that ends with the copies' file name, in their directory (the same)
        errs.append(f'{os.path.join(os.path.dirname(path), "Other" + os.path.basename(path))}:{inside}:0: error: unknown module prefix')
    if mode == 'sorryAx-green':
        ax = [(r, a.replace('[propext, ', '[propext, sorryAx, ') if r == 'TX0a' else a) for r, a in ax]
    if mode == 'sorryAx-TX5':
        ax = [(r, a.replace('[propext, ', '[propext, sorryAx, ') if r == 'TX5' else a) for r, a in ax]
    if mode in ENDS:                    # a whole answer, then a limit's text that is in no error: the answer must have ended the error before it
        answer = {'answer-ends': "'K7.x' depends on axioms: [propext, Quot.sound]", 'noaxioms-ends': "'K7.x' does not depend on any axioms",
                  'answer-wrap-ends': "'K7.x' depends on axioms: [propext,\n  Classical.choice, Quot.sound]"}[mode]   # 5 tracked answers wrap so
        errs[0] = errs[0] + '\n' + answer + '\n' + T['limit'][0]
    if mode == 'silent':
        ax = ax[:-1]
    # in the order a build prints: the imports' build, then the file's messages, its S4-KM line last, then the exit line
    out = ['Build completed successfully.'] + errs + [a for _, a in ax]
    if mode == 'sorry':
        out.append(f'{path}:{first}:8: warning: {T["sorry"]}')
    out += [] if mode == 'nokm' else [KM]
    out += {'exit137': ['saltbuild EXIT=137'], 'exit0': ['saltbuild EXIT=0'], 'exit-two': ['saltbuild EXIT=0', 'saltbuild EXIT=1']}.get(mode, [exit_line])
    print(*out, sep='\n')


# script, the IDs it is given, the change, the exit expected
AT, TIME = 'reds_at.py', 'reds_time.py'
LIMITS = ('limit', 'limit-kernel', 'limit-memory', 'limit-steps', 'limit-2line',     # a non-author read of #174 (F2): all but the first were passed
          'limit-after-quote', 'limit-after-info', 'limit-after-warning',          # its round-2 read (a NOTE): these three were passed
          'limit-after-answerlike', 'limit-after-noaxiomslike',                    # #175's read (F1): both passed at ac36e6e5
          'limit-after-answertail', 'limit-after-infocolon', 'limit-after-infotab',   # #176's NOTE; #175's read, F2 (refused already)
          'limit-after-answertail2', 'limit-after-answercomma', 'limit-after-answeropen')   # #179's read, LOW 1 (refused already)
OUTSIDE = ('outside', 'outside-file', 'outside-nopos',                               # the same read (N1): the last two were passed
           'outside-samebase', 'outside-prefixed')                                    # #175's read, F6: both passed at 9436de4f
ENDS = ('answer-ends', 'noaxioms-ends', 'answer-wrap-ends')                           # #175's read (F1): no control pinned the stop; want 0
CONTROLS = [(s, ids, m, 0 if m in ('good', *ENDS) else 1) for s, ids in ((AT, []), (AT, ['DM']), (TIME, []))
            for m in ('good', 'exit137', 'exit0', 'exit-two', 'sorry', 'nokm', *LIMITS, *OUTSIDE, *ENDS)]
CONTROLS += [(TIME, [], m, 1) for m in ('sorryAx-green', 'sorryAx-TX5', 'silent')]
CONTROLS += [(AT, ['AM9'], 'good', 2), (AT, ['DM', 'DM9'], 'good', 2), (TIME, ['TX99'], 'good', 2)]
# what the scripts at 3a29c234 passed (exit 0): (script, IDs, change); 'good' is the answer as it should be, which they pass too.
# Written before the run with the controls of #174's read: those scripts read no limit, sorry or exit line, and no error outside their file of copies.
BACKWARD = {(s, i, m) for s, i in ((AT, ''), (AT, 'DM'), (TIME, ''))
            for m in ('good', 'exit137', 'exit0', 'exit-two', 'sorry', *LIMITS, 'outside-file', 'outside-nopos', 'outside-samebase',
                      'outside-prefixed', *ENDS)} | \
    {(TIME, '', 'sorryAx-green'), (TIME, '', 'sorryAx-TX5'), (TIME, 'TX99', 'good')}


WHY = {'exit137': "exit lines ['137']", 'exit0': "exit lines ['0']", 'exit-two': "exit lines ['0', '1']", 'sorry': "use 'sorry'",
       'nokm': 'no S4-KM line', **{m: 'limits, not refutations' for m in LIMITS}, **{m: 'outside every copy' for m in OUTSIDE},
       'sorryAx-green': 'TX0a: [\'sorryAx\']', 'sorryAx-TX5': 'TX5: [\'sorryAx\']', 'silent': 'NOT REACHED'}


def run_all(s4, d, backward_run=False):
    stub_sh = os.path.join(d, 'saltbuild-stub.sh')
    open(stub_sh, 'w').write(f'#!/bin/sh\nexec "{sys.executable}" -I "{os.path.abspath(__file__)}" --stub "$@"\n')
    os.chmod(stub_sh, 0o755)
    seen = []
    for s, ids, mode, want in CONTROLS:
        work = tempfile.mkdtemp(dir=d)
        env = {**os.environ, 'K7': d, 'SALTBUILD': stub_sh, 'REDS_STUB': mode, 'REDS_S4': S4}
        r = subprocess.run([sys.executable, '-I', os.path.join(s4, s), work, *ids], capture_output=True, text=True, env=env, cwd=d)
        last = (r.stdout.strip().splitlines() or r.stderr.strip().splitlines() or [''])[-1]
        # the refusal must be for the change made, and for nothing else: every copy as recorded, the reason named
        if r.returncode == want == 1 and not backward_run and (
                'NOT AS RECORDED' in r.stdout or '(recorded:' in r.stdout or WHY[mode] not in r.stdout):
            last = f'REFUSED FOR ANOTHER REASON: {last}'
            r.returncode = -1
        seen.append((s, ' '.join(ids), mode, want, r.returncode, last))
    return seen


def mirror(d, rev):
    """s4/ as links, with the scripts at rev in place of these; k7/ beside it, for reds_time.py's parts."""
    root = tempfile.mkdtemp(dir=d)
    os.mkdir(os.path.join(root, 's4'))
    for e in os.listdir(S4):
        if e not in (AT, TIME):
            os.symlink(os.path.join(S4, e), os.path.join(root, 's4', e))
    for s in (AT, TIME):
        src = subprocess.run(['git', '-C', S4, 'show', f'{rev}:s4/{s}'], capture_output=True, text=True, check=True).stdout
        open(os.path.join(root, 's4', s), 'w', encoding='utf-8').write(src)
    os.symlink(os.path.join(os.path.dirname(S4), 'k7'), os.path.join(root, 'k7'))
    return os.path.join(root, 's4')


def main():
    if sys.argv[1:2] == ['--stub']:
        return stub(sys.argv[2])
    args = sys.argv[1:]
    backward = args == ['--backward']
    if not (args == [] or backward or (args[:1] == ['--at'] and len(args) == 2)):
        sys.exit(__doc__)
    rev = '3a29c234' if backward else (args[1] if args else None)
    with tempfile.TemporaryDirectory() as d:
        seen = run_all(mirror(d, rev) if rev else S4, d, backward)
    good = True
    passed = set()
    for s, ids, mode, want, rc, last in seen:
        if backward:
            if rc == 0:
                passed.add((s, ids, mode))
            print(f'{"PASSED " if rc == 0 else "refused"} {s} {ids or "(all)"} {mode}: exit {rc}: {last[:120]}')
        else:
            ok = rc == want
            good &= ok
            print(f'{"ok  " if ok else "MISS"} {s} {ids or "(all)"} {mode}: want {want}, saw {rc}: {last[:120]}')
    if backward:
        good = passed == BACKWARD
        for k in sorted(passed ^ BACKWARD):
            print('NOT AS LISTED:', k, 'passed' if k in passed else 'refused')
        same = sum(want == 0 and rc == 0 for _, _, _, want, rc, _ in seen)
        print(f'reds_checks --backward: the scripts at 3a29c234 passed {len(passed)} of {len(seen)} runs: the unchanged answer {same} times, and '
              f'{len(passed) - same} of the {sum(want != 0 for _, _, _, want, _, _ in seen)} changes;', 'as listed' if good else 'NOT as listed')
    else:
        print(f'reds_checks{" --at " + rev if rev else ""}: {len(seen)} controls, {sum(rc == want for _, _, _, want, rc, _ in seen)} as expected')
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    main()
