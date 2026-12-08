#!/usr/bin/env python3
"""plants_921.py — STATUS-vir row 921: score_921.py goes FALSE on each planted defect, and on exactly the predictions named (the
idiom law: a check is validated by its ability to fail). Each plant copies the run's output directory (and the stored row 920
output and red diffs) to a temporary directory, rewrites ONE line (its pattern must match exactly one line) or appends one, and
scores the copy in-process; nothing stored is edited.

usage (from brownfield/): python3 -I object-NEXT887/row921/plants_921.py OUTDIR     (rc 0 iff every plant reds exactly its named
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
spec =importlib.util.spec_from_file_location('score_921', os.path.join(HERE, 'score_921.py'))
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)

# (name, file in the copied tree, pattern matching exactly one line or None to append, new line (a function of the old), FALSE)
PLANTS = [
    ('K1 G_mem reads one log', 'out/chain-logs-921.out', r'^== G_mem', lambda l: l.replace('2 attributed', '1 attributed'), 'TW2'),
    ('K2 sum_copy stage 7', 'out/chain-logs-921.out', r'^  sum_copy \(row 813\) ', lambda l: l.replace('  8  ', '  7  '), 'TW3'),
    # K3's first cut deleted `ABSENT  bf-799`, a line c-ares whole prints byte-identically: the one-line guard refused it
    ('K3 the UNCITED count 82', 'out/chain-logs-921.out', r'^== hardened _out', lambda l: l.replace('83 UNCITED', '82 UNCITED'),
     'TW4'),
    ('K4 an owner stage moved', 'out/chain-logs-921.out', r'^  UNCITED bf-873 ', lambda l: l.replace('/ main', '/ X1/X2'), 'TW5'),
    ('K5 an OWNED BY lost', 'out/chain-logs-921.out', r'^  UNCITED bf-868 ', lambda l: l.split('  OWNED BY')[0], 'TW6'),
    ('K6 a REFUSED line', 'out/chain-logs-921.out', None, lambda l: 'REFUSED: planted', 'TW1 TW6'),
    ('K7 a red line lost', 'red/diff-918.txt', r'^<   UNCITED bf-777 ', lambda l: None, 'TW7'),
    ('K8 one label lost', 'out/headline-rows.out', r'cares_p1_x86j_out', lambda l: l.replace('; hardened _out twins', ''), 'TW9'),
    ('K9 a selftest arm lost', 'out/chain-logs-selftest.out', r'^SELFTEST', lambda l: l.replace('5 of 5', '4 of 5'), 'TW10'),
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


def main(outdir):
    bad = 0
    for name, f, pat, fn, want in PLANTS:
        tmp = tempfile.mkdtemp()
        try:
            shutil.copytree(outdir, os.path.join(tmp, 'out'))
            shutil.copytree(os.path.join(HERE, 'red'), os.path.join(tmp, 'red'))
            shutil.copy(S.STORED920, os.path.join(tmp, 'chain-logs-920.out'))
            err = plant(tmp, f, pat, fn)
            S.STORED920, S.RED = os.path.join(tmp, 'chain-logs-920.out'), os.path.join(tmp, 'red')
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = S.main(os.path.join(tmp, 'out')) if not err else None
            false = sorted(l.split()[0] for l in buf.getvalue().splitlines() if l.endswith(' FALSE'))
        finally:
            S.STORED920, S.RED = os.path.join(OBJ, 'row920', 'chain-logs-920.out'), os.path.join(HERE, 'red')
            shutil.rmtree(tmp)
        ok = not err and rc == 1 and false == sorted(want.split())
        bad += not ok
        print('%-26s rc=%s FALSE=%s want=%s %s' % (name, rc, false, sorted(want.split()),
                                                   'RED as named' if ok else 'NOT AS NAMED' + (' (%s)' % err if err else '')))
    print('plants_921: %d of %d plants red exactly their named predictions' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: plants_921.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
