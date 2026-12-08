#!/usr/bin/env python3
"""plants_923.py — STATUS-vir row 923 part (b1): score_923.py changes its verdict on each planted defect, and on exactly the
predictions named (the idiom law: a check is validated by its ability to fail). Three recorded verdicts are FALSE (CR2, CR4,
CR6), so a plant is read against the UNPLANTED copy's verdicts: the set of predictions whose verdict MOVES must equal the named
set (a plant may move a FALSE to HOLDS or PART FALSE). Each plant copies the run's output directory and row 922's stored
outputs to a temporary directory, rewrites ONE line (its pattern must match exactly one line) or appends one, and scores the
copy in-process; nothing stored is edited.

CR6 sums S6..S17's counts, so any count plant there also moves the stage prediction that holds it: R6 and R7 name both.

usage (from brownfield/): python3 -I object-NEXT887/row923/plants_923.py OUTDIR     (rc 0 iff every plant moves exactly its named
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
spec = importlib.util.spec_from_file_location('score_923', os.path.join(HERE, 'score_923.py'))
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)

CL = 'out/chain-logs-923.out'
# (name, file in the copied tree, pattern matching exactly one line or None to append, new line (a function of the old), MOVED)
PLANTS = [
    ('R1 a REFUSED line', CL, None, lambda l: 'REFUSED: planted', 'CR1 CR7'),
    ('R2 the predicted header', CL, r'^== crc32 S2B and its',
     lambda l: re.sub(r'\d+ attributed, \d+ UNCITED', '57 attributed, 0 UNCITED', l), 'CR2'),
    ('R3 CV safety reads 2', CL, r'^  CV safety \(row 565\) +3  200\.\.202$',
     lambda l: l.replace('  3  200..202', '  2  200..201'), 'CR3'),
    ('R4 compile_x86 runs moved', CL, r'^  compile_x86 \(row 579\) ', lambda l: l.replace('249, 251..252', '249..251'), 'CR5'),
    ('R5 an old section moved', CL, r'^== G_mem', lambda l: l.replace('2 attributed', '1 attributed'), 'CR7'),
    ('R6 inst reads +4 (sum 34)', CL, r'^  inst \(row 575\) ', lambda l: l[:43] + '%3d' % (int(l[43:46]) + 4) + l[46:],
     'CR4 CR6'),
    ('R7 thin reads +4 (S6..S17 51)', CL, r'^  the thin B chain ', lambda l: l[:43] + '%3d' % (int(l[43:46]) + 4) + l[46:],
     'CR5 CR6'),
    ('R8 a new label lost', 'out/headline-rows.out', r'^PLAIN +crc32_x86 ',
     lambda l: l.replace('MEASURED BY crc32 S2B and its infrastructure', 'UNMEASURED'), 'CR9'),
    ('R9 a selftest arm lost', 'out/chain-logs-selftest.out', r'^SELFTEST', lambda l: l.replace('5 of 5', '4 of 5'), 'CR10'),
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
        lines[hit[0]:hit[0] + 1] = [new]
    open(p, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    return None


def verdicts(outdir, stored):
    S.STORED922 = stored
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            S.main(outdir)
    finally:
        S.STORED922 = os.path.join(OBJ, 'row922')
    return dict(re.match(r'^(CR\d+) +(.*)$', l).groups() for l in buf.getvalue().splitlines() if re.match(r'^CR\d+ ', l))


def main(outdir):
    base = verdicts(outdir, os.path.join(OBJ, 'row922'))
    bad = 0
    for name, f, pat, fn, want in PLANTS:
        tmp = tempfile.mkdtemp()
        try:
            shutil.copytree(outdir, os.path.join(tmp, 'out'))
            for g in ('chain-logs-922.out', 'headline-rows.out'):
                shutil.copy(os.path.join(OBJ, 'row922', g), os.path.join(tmp, g))
            err = plant(tmp, f, pat, fn)
            got = verdicts(os.path.join(tmp, 'out'), tmp) if not err else {}
        finally:
            shutil.rmtree(tmp)
        moved = sorted(k for k in base if got.get(k) != base[k]) if not err else None
        ok = not err and moved == sorted(want.split())
        bad += not ok
        print('%-30s MOVED=%s want=%s %s' % (name, moved, sorted(want.split()),
                                             'MOVED as named' if ok else 'NOT AS NAMED' + (' (%s)' % err if err else '')))
    print('plants_923: %d of %d plants move exactly their named predictions' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: plants_923.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
