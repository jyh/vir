#!/usr/bin/env python3
"""reds_checks.py: the controls of reds_at.py (both files) and reds_time.py, without Lean. SALTBUILD is a stand-in (this file, called with --stub) that
reads the file of copies the script wrote and answers as a build would, with the errors where the script's own table records them, an axiom line for
each `#print axioms`, the S4-KM line and the exit line. Each control then changes one thing in that answer, and the script must exit as expected:
0 for the answer as it should be, 1 for each change, 2 for an ID that is not a control. A second read of #173 found that the scripts passed these.
With --backward the same controls run against the scripts at 3a29c234 (master after #173), in a mirror of s4/, and the changes that they passed
(exit 0) are printed; the run exits 0 iff those are exactly the ones listed in BACKWARD below."""
import os, re, shutil, subprocess, sys, tempfile

S4 = os.path.dirname(os.path.abspath(__file__))
KM = 'S4-KM the code form VIRC.WCode.mop is in this compiler: true'
LIMIT_TEXT = '(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached'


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
    if mode == 'limit':
        errs[0] = errs[0].replace('omega could not prove the goal:', LIMIT_TEXT)
    if mode == 'outside':
        errs.append(f'{path}:1:0: error: unknown module prefix')
    if mode == 'sorryAx-green':
        ax = [(r, a.replace('[propext, ', '[propext, sorryAx, ') if r == 'TX0a' else a) for r, a in ax]
    if mode == 'sorryAx-TX5':
        ax = [(r, a.replace('[propext, ', '[propext, sorryAx, ') if r == 'TX5' else a) for r, a in ax]
    if mode == 'silent':
        ax = ax[:-1]
    out = errs + [a for _, a in ax]
    if mode == 'sorry':
        out.append(f"{path}:{first}:8: warning: declaration uses 'sorry'")
    out += ['Build completed successfully.'] + ([] if mode == 'nokm' else [KM])
    out += {'exit137': ['saltbuild EXIT=137'], 'exit0': ['saltbuild EXIT=0'], 'exit-two': ['saltbuild EXIT=0', 'saltbuild EXIT=1']}.get(mode, [exit_line])
    print(*out, sep='\n')


# script, the IDs it is given, the change, the exit expected
AT, TIME = 'reds_at.py', 'reds_time.py'
CONTROLS = [(s, ids, m, 0 if m == 'good' else 1) for s, ids in ((AT, []), (AT, ['DM']), (TIME, []))
            for m in ('good', 'exit137', 'exit0', 'exit-two', 'sorry', 'nokm')]
CONTROLS += [(AT, ids, m, 1) for ids in ([], ['DM']) for m in ('limit', 'outside')]
CONTROLS += [(TIME, [], m, 1) for m in ('sorryAx-green', 'sorryAx-TX5', 'silent')]
CONTROLS += [(AT, ['AM9'], 'good', 2), (AT, ['DM', 'DM9'], 'good', 2), (TIME, ['TX99'], 'good', 2)]
# what the scripts at 3a29c234 passed (exit 0): (script, IDs, change); 'good' is the answer as it should be, which they pass too
BACKWARD = {(s, i, m) for s, i in ((AT, ''), (AT, 'DM'), (TIME, '')) for m in ('good', 'exit137', 'exit0', 'exit-two', 'sorry')} | \
    {(AT, i, 'limit') for i in ('', 'DM')} | {(TIME, '', 'sorryAx-green'), (TIME, '', 'sorryAx-TX5'), (TIME, 'TX99', 'good')}


WHY = {'exit137': "exit lines ['137']", 'exit0': "exit lines ['0']", 'exit-two': "exit lines ['0', '1']", 'sorry': "use 'sorry'",
       'nokm': 'no S4-KM line', 'limit': 'limits, not refutations', 'outside': 'outside every copy', 'sorryAx-green': 'TX0a: [\'sorryAx\']',
       'sorryAx-TX5': 'TX5: [\'sorryAx\']', 'silent': 'NOT REACHED'}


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


def mirror(d):
    """s4/ as links, with the scripts at 3a29c234 in place of these; k7/ beside it, for reds_time.py's parts."""
    root = tempfile.mkdtemp(dir=d)
    os.mkdir(os.path.join(root, 's4'))
    for e in os.listdir(S4):
        if e not in (AT, TIME):
            os.symlink(os.path.join(S4, e), os.path.join(root, 's4', e))
    for s in (AT, TIME):
        src = subprocess.run(['git', '-C', S4, 'show', f'3a29c234:s4/{s}'], capture_output=True, text=True, check=True).stdout
        open(os.path.join(root, 's4', s), 'w', encoding='utf-8').write(src)
    os.symlink(os.path.join(os.path.dirname(S4), 'k7'), os.path.join(root, 'k7'))
    return os.path.join(root, 's4')


def main():
    if sys.argv[1:2] == ['--stub']:
        return stub(sys.argv[2])
    backward = sys.argv[1:] == ['--backward']
    with tempfile.TemporaryDirectory() as d:
        seen = run_all(mirror(d) if backward else S4, d, backward)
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
        print(f'reds_checks --backward: the scripts at 3a29c234 passed {len(passed)} of {len(seen)} changes;', 'as listed' if good else 'NOT as listed')
    else:
        print(f'reds_checks: {len(seen)} controls, {sum(rc == want for _, _, _, want, rc, _ in seen)} as expected')
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    main()
