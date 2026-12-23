#!/usr/bin/env python3
"""plants_922.py — STATUS-vir row 922 part (a): score_922.py changes its verdict on each planted defect, and on exactly the
predictions named (the idiom law: a check is validated by its ability to fail). Two of the recorded verdicts are already PART
FALSE (CP3, CP6), so a plant is read against the UNPLANTED copy's verdicts: the set of predictions whose verdict moves must equal
the named set. Each plant copies the run's output directory and row 921's stored outputs to a temporary directory, rewrites ONE
line (its pattern must match exactly one line) or appends one, and scores the copy in-process; nothing stored is edited.

usage (from brownfield/): python3 -I object-NEXT887/row922/plants_922.py OUTDIR     (rc 0 iff every plant moves exactly its named
predictions)"""
import contextlib
import importlib.util
import io
import os
import re
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.dirname(HERE)
sys.dont_write_bytecode = True   # no __pycache__ beside the stored outputs (diff -r would list it)
spec = importlib.util.spec_from_file_location('score_922', os.path.join(HERE, 'score_922.py'))
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)

CL = 'out/chain-logs-922.out'
# (name, file in the copied tree, pattern matching exactly one line or None to append, new line (a function of the old), MOVED)
PLANTS = [
    ('Q1 strlcpy stage 3 reads 6', CL, r'^  3 +7  262\.\.268$', lambda l: l.replace('  7  ', '  6  '), 'CP2'),
    ('Q2 D6 total 9', CL, r'^== sudo D6 plain', lambda l: l.replace('10 attributed', '9 attributed'), 'CP3'),
    ('Q3 an owner stage moved', CL, r'^  UNCITED bf-297 ', lambda l: l.replace('/ 4', '/ 3'), 'CP4'),
    ('Q4 adler 0b reads 6', CL, r'^  0b +7  283\.\.289$', lambda l: l.replace('  7  ', '  6  '), 'CP5'),
    ('Q5 sum_copy total 16', CL, r'^== sum_copy plain', lambda l: l.replace('17 attributed', '16 attributed'), 'CP6'),
    ('Q6 m2 value L2 short', CL, r'^  value L2 ', lambda l: l.replace('336..340', '336..339'), 'CP7'),
    ('Q7 a REFUSED line', CL, None, lambda l: 'REFUSED: planted', 'CP1 CP8'),
    ('Q8 an old section moved', CL, r'^== G_mem', lambda l: l.replace('2 attributed', '1 attributed'), 'CP8'),
    ('Q9 a new label lost', 'out/headline-rows.out', r'^PLAIN +adler_x86 ',
     lambda l: l.replace('MEASURED BY adler plain S2B', 'UNMEASURED'), 'CP10'),
    ('Q10 a selftest arm lost', 'out/chain-logs-selftest.out', r'^SELFTEST', lambda l: l.replace('5 of 5', '4 of 5'), 'CP11'),
]


def plant(tmp, f, pat, fn):
    p = os.path.join(tmp, f)
    lines = open(p, encoding='utf-8').read().splitlines()
    if pat is None:
        lines.append(fn(None))
    else:
        hit = [i for i, l in enumerate(lines) if re.search(pat, l)]
        if len(hit) != 1:
            return 'PATTERN MATCHED %d LINES' % len(hit)
        new = fn(lines[hit[0]])
        if new == lines[hit[0]]:
            return 'PLANT CHANGED NOTHING'
        lines[hit[0]:hit[0] + 1] = [] if new is None else [new]
    open(p, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    return None


def verdicts(outdir, stored):
    S.STORED921 = stored
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            S.main(outdir)
    finally:
        S.STORED921 = os.path.join(OBJ, 'row921')
    return dict(re.match(r'^(CP\d+) +(.*)$', l).groups() for l in buf.getvalue().splitlines() if re.match(r'^CP\d+ ', l))


def main(outdir):
    base = verdicts(outdir, os.path.join(OBJ, 'row921'))
    bad = 0
    for name, f, pat, fn, want in PLANTS:
        tmp = tempfile.mkdtemp()
        try:
            shutil.copytree(outdir, os.path.join(tmp, 'out'))
            for g in ('chain-logs-921.out', 'headline-rows.out'):
                shutil.copy(os.path.join(OBJ, 'row921', g), os.path.join(tmp, g))
            err = plant(tmp, f, pat, fn)
            got = verdicts(os.path.join(tmp, 'out'), tmp) if not err else {}
        finally:
            shutil.rmtree(tmp)
        moved = sorted(k for k in base if got.get(k) != base[k]) if not err else None
        ok = not err and moved == sorted(want.split())
        bad += not ok
        print('%-28s MOVED=%s want=%s %s' % (name, moved, sorted(want.split()),
                                             'MOVED as named' if ok else 'NOT AS NAMED' + (' (%s)' % err if err else '')))
    print('plants_922: %d of %d plants move exactly their named predictions' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: plants_922.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
