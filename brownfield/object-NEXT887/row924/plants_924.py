#!/usr/bin/env python3
"""plants_924.py — STATUS-vir row 924: score_924.py changes its verdict on each planted defect, and on exactly the predictions
named (the idiom law: a check is validated by its ability to fail). Three recorded verdicts are FALSE (CS1, CS3, CS4), so a plant
is read against the UNPLANTED copy's verdicts: the set of predictions whose verdict MOVES must equal the named set (R2, R3 and
R11 move a FALSE to HOLDS by writing the pin's figures into the copy). Each plant copies the run's output directory and row 923's
stored outputs to a temporary directory, applies its edits in order (each pattern must match exactly one line; (pattern, k) edits
the line k after it; None appends), and scores the copy in-process; nothing stored is edited.

usage (from brownfield/): python3 -I object-NEXT887/row924/plants_924.py OUTDIR     (rc 0 iff every plant moves exactly its named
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
spec = importlib.util.spec_from_file_location('score_924', os.path.join(HERE, 'score_924.py'))
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)

CL, HR, MU = 'out/chain-logs-924.out', 'out/headline-rows.out', 'out/row924-mutants.out'
cnt = lambda n, runs: (lambda l: l[:43] + '%3d' % n + '  ' + runs)
# (name, [(file, pattern or None to append, new line as a function of the old)], MOVED)
PLANTS = [
    ('R1 a REFUSED line', [(CL, None, lambda l: 'REFUSED: planted')], "CS1' CS7"),
    ('R2 chain 24 at the pin\'s split', [(CL, r'^  stage A, u32_add typed ', cnt(2, '51..52')),
                                         (CL, r'^  land \(row 518\) ', cnt(4, '56..59')),
                                         (CL, r'^  u32_add concrete, steps 1-4 ', cnt(16, '62..77')),
                                         (CL, r'^  autoImplicit off \(row 522\) ', cnt(1, '60'))], 'CS3'),
    ('R3 chain 25 at the pin\'s split', [(CL, (r'^  0b  +5  401\.\.405$', 1), cnt(1, '404')),
                                         (CL, r'^  0b  +5  401\.\.405$', cnt(3, '401..403')),
                                         (CL, r'^  2  +1  406$', cnt(2, '405..406')), (CL, r'^  4  +4  408\.\.411$', cnt(2, '408..409')),
                                         (CL, r'^  item 5 at x86 ', cnt(2, '410..411'))], 'CS4'),
    ('R4 a c-ares log moved a stage', [(CL, r'^  count 3 ', cnt(2, '429..430')), (CL, r'^  count 4 ', cnt(1, '431'))], 'CS5'),
    ('R5 c-ares reads 44', [(CL, r'^== c-ares item 5 at x86', lambda l: l.replace('45 attributed', '44 attributed'))],
     'CS5 CS6'),
    ('R6 a second WIDE line', [(CL, r'^  UNCITED bf-54 ', lambda l: l + '\n  WIDE    bf-1..99 in RESULTS-LAND.md (planted)')],
     "CS1'"),
    ('R7 an old section moved', [(CL, r'^== G_mem', lambda l: l.replace('2 attributed', '1 attributed'))], 'CS7'),
    ('R8 a new label lost', [(HR, r'^PLAIN +land_x86_run ', lambda l: re.sub(r'MEASURED BY .*$', 'UNMEASURED', l))], 'CS9'),
    ('R9 a selftest arm lost', [('out/chain-logs-selftest.out', r'^SELFTEST', lambda l: l.replace('5 of 5', '4 of 5'))],
     'CS10'),
    ('R10 the unpadded run reads 34 ABSENT', [(MU, r'^  --chains 24: ',
                                              lambda l: l.replace('0 UNCITED, 35 ABSENT', '1 UNCITED, 34 ABSENT'))], 'CS2'),
    ('R11 the pinned rule reads 26 sections', [(MU, r'^  --chains 26: REFUSED',
                                                lambda l: None)], 'CS1'),
]


def plant(tmp, edits):
    for f, pat, fn in edits:
        p = os.path.join(tmp, f)
        lines = open(p, encoding='utf-8').read().splitlines()
        if pat is None:
            lines.append(fn(None))
        else:
            pat, k = pat if isinstance(pat, tuple) else (pat, 0)   # (anchor, k): the line k after the anchor's one match
            hit = [i + k for i, l in enumerate(lines) if re.search(pat, l)]
            if len(hit) != 1:
                return 'PATTERN %r MATCHED %d LINES' % (pat, len(hit))
            new = fn(lines[hit[0]])
            if new is None:   # R11: the line the pinned rule WOULD give, built from the copy's own chain 26 header
                h = [l for l in open(os.path.join(tmp, CL), encoding='utf-8').read().splitlines()
                     if l.startswith('== c-ares item 5 at x86')]
                new = '  --chains 26: 26 sections; last: ' + (h[0] if len(h) == 1 else '?')
            if new == lines[hit[0]]:
                return 'PLANT CHANGED NOTHING'
            lines[hit[0]:hit[0] + 1] = [new]
        open(p, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    return None


def verdicts(outdir, stored):
    S.STORED923 = stored
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            S.main(outdir)
    finally:
        S.STORED923 = os.path.join(OBJ, 'row923')
    return dict(re.match(r"^(CS\d+'?) +(.*)$", l).groups() for l in buf.getvalue().splitlines() if re.match(r"^CS\d+'? ", l))


def main(outdir):
    base = verdicts(outdir, os.path.join(OBJ, 'row923'))
    bad = 0
    for name, edits, want in PLANTS:
        tmp = tempfile.mkdtemp()
        try:
            shutil.copytree(outdir, os.path.join(tmp, 'out'))
            for g in ('chain-logs-923.out', 'headline-rows.out'):
                shutil.copy(os.path.join(OBJ, 'row923', g), os.path.join(tmp, g))
            err = plant(tmp, edits)
            got = verdicts(os.path.join(tmp, 'out'), tmp) if not err else {}
        finally:
            shutil.rmtree(tmp)
        moved = sorted(k for k in base if got.get(k) != base[k]) if not err else None
        ok = not err and moved == sorted(want.split())
        bad += not ok
        print('%-38s MOVED=%s want=%s %s' % (name, moved, sorted(want.split()),
                                             'MOVED as named' if ok else 'NOT AS NAMED' + (' (%s)' % err if err else '')))
    print('plants_924: %d of %d plants move exactly their named predictions' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: plants_924.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
