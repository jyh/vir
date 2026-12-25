#!/usr/bin/env python3
"""chain_guard.py — STATUS-vir row 940 (PREDICTIONS-CHAIN-GUARD-940): refuse an edit to a declared chain stage file that moves
a stored run. RUN IT BEFORE COMMITTING ANY EDIT TO A FILE NAMED IN tools/chain_logs.py's CHAINS.

The hazard (row 936): a dated insertion that ADDS a line to a stage file moves stored runs that keep line numbers (run_925's
census stores line numbers and a total), and regen_935.sh prints that as DIFFERS and still exits 0. Put a dated insertion on an
existing line, never on a line of its own; if a line must be added, the stored runs are re-scored in a new row.

usage (any cwd):
  python3 -I tools/chain_guard.py --lines   each declared stage file's line count at the working tree against its count at
                                            the SCORED SHA; rc 1 naming each file that changed (fast; no run is executed)
  python3 -I tools/chain_guard.py --regen   the newest stored regen script, run into a fresh scratch directory; its stdout
                                            must be byte-equal to the stored output beside it; rc 1 and the diff otherwise
  python3 -I tools/chain_guard.py --cover   (row 948) every stored run that names a chain reader must be RUN by the newest
                                            regen: its own row's run is PENDING (guarded from the next regen on), any other
                                            is UNCOVERED, rc 1. A row that stores a regen adds every earlier chain run to it
  python3 -I tools/chain_guard.py           all three
The NEWEST regen is the highest row N with both object-NEXT887/rowN/regen_N.sh and regen-N.out (by construction, never a
typed row). The SCORED SHA is the commit that last stored that regen-N.out. The expectation of --regen is that stored file
(its known DIFFERS lines included), so it is derived, never typed. rc 2: a missing regen or a git failure.
LIMITS: --lines sees line counts only; a same-line edit that adds a citation or a form is seen by --regen alone. --regen runs
every stored run the regen script names (about as long as the regen itself)."""
import difflib
import os
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OBJ = os.path.join(ROOT, 'object-NEXT887')


def die(msg):
    print('chain_guard: REFUSED: ' + msg)
    sys.exit(2)


def newest_regen():
    best = None
    for d in os.listdir(OBJ):
        m = re.fullmatch(r'row(\d+)', d)
        if not m:
            continue
        n = m.group(1)
        sh, out = os.path.join(OBJ, d, 'regen_%s.sh' % n), os.path.join(OBJ, d, 'regen-%s.out' % n)
        if os.path.isfile(sh) and os.path.isfile(out) and (best is None or int(n) > int(best[0])):
            best = (n, sh, out)
    if best is None:
        die('no object-NEXT887/rowN/ holds both regen_N.sh and regen-N.out')
    return best


def git(*args):
    r = subprocess.run(['git'] + list(args), cwd=ROOT, capture_output=True)
    if r.returncode != 0:
        die('git %s: rc %d' % (' '.join(args[:2]), r.returncode))
    return r.stdout


def stage_files():
    g = runpy.run_path(os.path.join(HERE, 'chain_logs.py'), run_name='chain_guard')
    files = []
    for _, _, stages in g['CHAINS']:
        for _, fs in stages:
            for f in fs:
                if f not in files:
                    files.append(f)
    return files


def lines_arm(out_path):
    rel_out = os.path.relpath(out_path, ROOT)
    sha = git('log', '-1', '--format=%H', '--', rel_out).decode().strip()
    if not sha:
        die('%s has no commit' % rel_out)
    files = stage_files()
    changed = 0
    for f in files:
        now = open(os.path.join(ROOT, f), 'rb').read().count(b'\n')
        then = git('show', '%s:./%s' % (sha, f)).count(b'\n')
        if now != then:
            changed += 1
            print('LINES CHANGED %s: %d at %s, %d now (%+d)' % (f, then, sha[:8], now, now - then))
    print('chain_guard --lines: %d declared stage files, %d changed since the scored sha %s (it stored %s)'
          % (len(files), changed, sha[:8], rel_out))
    return 1 if changed else 0


def regen_arm(n, sh, out_path):
    tmp = tempfile.mkdtemp(prefix='chain_guard-')
    try:
        r = subprocess.run(['bash', os.path.relpath(sh, ROOT), os.path.join(tmp, 'scratch')], cwd=ROOT,
                           capture_output=True)
        want = open(out_path, 'rb').read()
        if r.stdout == want:
            print('chain_guard --regen: regen_%s rc %d, stdout EQUALS %s (%d bytes)'
                  % (n, r.returncode, os.path.relpath(out_path, ROOT), len(want)))
            return 0
        a = want.decode('utf-8', 'replace').splitlines(keepends=True)
        b = r.stdout.decode('utf-8', 'replace').splitlines(keepends=True)
        sys.stdout.writelines(difflib.unified_diff(a, b, 'stored regen-%s.out' % n, 'fresh regen_%s stdout' % n))
        print('chain_guard --regen: regen_%s rc %d, stdout DIFFERS from %s: a stored run moved (DIFFERS lines above)'
              % (n, r.returncode, os.path.relpath(out_path, ROOT)))
        return 1
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def chain_readers():
    """basenames of every .py under tools/ and object-NEXT887/ whose source names chain_logs (row 948, by construction)"""
    names = {'chain_logs.py'}
    for top in (HERE, OBJ):
        for d, _, fs in os.walk(top):
            for f in fs:
                if f.endswith('.py') and f != 'chain_guard.py':
                    with open(os.path.join(d, f), encoding='utf-8', errors='replace') as fh:
                        if 'chain_logs' in fh.read():
                            names.add(f)
    return names


def cover_arm(n, sh):
    readers = chain_readers()
    runs = {}
    for d in sorted(os.listdir(OBJ)):
        p = os.path.join(OBJ, d)
        if not os.path.isdir(p):
            continue
        for f in sorted(os.listdir(p)):
            m = re.fullmatch(r'(run_\d+)\.sh', f)
            if m:
                text = open(os.path.join(p, f), encoding='utf-8', errors='replace').read()
                if 'chain_logs' in text or any(r in text for r in readers):
                    runs[m.group(1)] = d
    covered = set(re.findall(r'\b\w+:(run_\d+):', open(sh, encoding='utf-8').read()))
    own = 'run_%s' % n
    pending = sorted(r for r in runs if r not in covered and r == own)
    unc = sorted((r for r in runs if r not in covered and r != own), key=lambda r: int(r[4:]))
    for r in unc:
        print('UNCOVERED %s (object-NEXT887/%s): it names a chain reader and regen_%s does not run it' % (r, runs[r], n))
    print('chain_guard --cover: %d stored runs name a chain reader (%d reader files); regen_%s runs %d of them; PENDING %s; '
          'UNCOVERED %d' % (len(runs), len(readers), n, len(set(runs) & covered), ', '.join(pending) or '-', len(unc)))
    return 1 if unc else 0


def main(argv):
    a = argv[1:]
    if a not in ([], ['--lines'], ['--regen'], ['--cover']):
        print(__doc__)
        return 2
    n, sh, out = newest_regen()
    rc = 0
    if a in ([], ['--lines']):
        rc |= lines_arm(out)
    if a in ([], ['--regen']):
        rc |= regen_arm(n, sh, out)
    if a in ([], ['--cover']):
        rc |= cover_arm(n, sh)
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv))
