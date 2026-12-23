#!/usr/bin/env python3
"""plants_937.py — STATUS-vir row 937: score_937 can FAIL. Each plant copies OUT, this directory and row 935's stored tree (from
score_937's own NX, taken at import) into a scratch tree, changes one file (one exact text, `want` occurrences; or, for PH12, the
whole file replaced by another stored file's bytes), re-scores, and must flip exactly the verdicts it names. PH8's plant reaches
PH13 too (PH13 reads PH8). PH12 is FALSE as recorded: its plant puts the isolating plant's guard output in its place (the old ONE
AND no L2 fixture), which reads PH12's text, and it must flip to HOLDS.

usage (from brownfield/): python3 -I -B object-NEXT887/row937/plants_937.py OUT SCRATCH   (SCRATCH must not exist)"""
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_937 as S  # noqa: E402

O, H = 'out', 'row937'
NX0 = S.NX
PLANTS = [
    ('PH1', H + '/red/selftest-red.out', 'read [0, 85, 86]', 'read [0, 86]', 1),
    ('PH2', O + '/selftest.out', 'PASS: 5 of 5', 'FAIL: 4 of 5', 1),
    ('PH3', H + '/shapes-after.out', '  PREDICTIONS-T-LAYER.md:66 bf-0NN -> 0 not read; chains 42',
     '  PREDICTIONS-T-LAYER.md:66 bf-0NN -> 0 READ; chains 42', 1),
    ('PH4', O + '/chain-logs-937.out', '== musl v1.1.2 (', '== musl v1.1.3 (', 1),
    ('PH5', O + '/census-937.out', '7 in no span)', '8 in no span)', 1),
    ('PH6', O + '/late-42.out', '0 numbers a LIMIT in 0 chains', '1 numbers a LIMIT in 1 chains', 1),
    ('PH7', O + '/uncovered-937.out', 'in none 6', 'in none 7', 1),
    ('PH8 PH13', H + '/regen-937.out', '    > CL12  HOLDS (RECORDED FALSE)', '    > CL12  FALSE ', 1),
    ('PH9', H + '/red/guard-at-rule.out', '+    16a18,19', '+    16a18,20', 1),
    ('PH10', H + '/regen-937.out', '    16a18,19', '    16a18,20', 1),
    ('PH11', H + '/guard-937.out', 'stdout EQUALS', 'stdout DIFFERS', 1),
    ('PH12', H + '/red/guard-plant-old-one.out', None, H + '/red/guard-plant-pre937-code.out', 0),
    ('PH13', H + '/red/guard-rule-only.out', 'stdout EQUALS', 'stdout DIFFERS', 1)]


def main():
    if len(sys.argv) != 3 or os.path.exists(sys.argv[2]):
        print('usage: plants_937.py OUT SCRATCH   (SCRATCH must not exist)')
        return 2
    out, scratch = sys.argv[1], sys.argv[2]
    base = S.verdicts(out)
    bad = 0
    for i, (names, rel, old, new, want) in enumerate(PLANTS):
        t = os.path.join(scratch, 'p%02d' % i)
        shutil.copytree(out, os.path.join(t, O))
        shutil.copytree(HERE, os.path.join(t, H), ignore=shutil.ignore_patterns('__pycache__'))
        shutil.copytree(os.path.join(NX0, 'row935'), os.path.join(t, 'row935'))
        p = os.path.join(t, rel)
        txt = open(p, encoding='utf-8').read()
        if old is None:
            ok = True
            txt = open(os.path.join(t, new), encoding='utf-8').read()
        else:
            ok = txt.count(old) == want
            txt = txt.replace(old, new, 1)
        open(p, 'w', encoding='utf-8').write(txt)
        S.HERE, S.NX = os.path.join(t, H), t
        got = S.verdicts(os.path.join(t, O))
        flips = sorted(k for k in got if got[k] != base[k])
        ok = ok and flips == sorted(names.split())
        bad += not ok
        print('plant %-9s %-34s flips %s %s' % (names, rel, ','.join(flips) or '-', 'as named' if ok else 'NOT AS NAMED'))
    print('plants_937: %d of %d flip as named' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
