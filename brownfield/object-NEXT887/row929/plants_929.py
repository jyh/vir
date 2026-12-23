#!/usr/bin/env python3
"""plants_929.py — STATUS-vir row 929: score_929 can FAIL. Each plant copies OUT and the stored files score_929 reads into a
scratch tree, replaces one text (first occurrence) in each file it names (keyed by WHOLE path), re-scores, and must flip
exactly the verdicts it names. CL11' reaches CL12 and CL13 (CL12 reads run_928's line) and CL12 reaches CL13 (CL13 is CL12
plus a name test): their plants name those sets.

usage (from brownfield/): python3 -I -B object-NEXT887/row929/plants_929.py OUT SCRATCH   (SCRATCH must not exist)"""
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_929 as S  # noqa: E402

O, H = 'out', 'row929'
PLANTS = [
    ('CL1', [(O + '/chain-logs-929.out', 'OWNED BY', 'OWNED_BY', 0), ('row926/chain-logs-926.out', 'OWNED BY', 'OWNED_BY', 0)]),
    ('CL2', [(O + '/chain-logs-929.out', '  weighted planner (row 612)                 0', '  weighted planner (row 612)                 1', 1)]),
    ('CL3', [(O + '/chain-logs-929.out', 'bf-348..bf-349 (2 numbers), 2 attributed', 'bf-348..bf-349 (2 numbers), 1 attributed', 1)]),
    ('CL4', [(O + '/chain-logs-929.out', 'bf-350..bf-352 (3 numbers), 3 attributed', 'bf-350..bf-352 (3 numbers), 2 attributed', 1)]),
    ('CL5', [(O + '/chain-logs-929.out', 'S6e the version theorem (step 6)           2', 'S6e the version theorem (step 6)           1', 1)]),
    ('CL6', [(O + '/census-selftest.out', 'PASS: 2 of 2', 'FAIL: 1 of 2', 1)]),
    ('CL7', [(O + '/uncovered-929.out', 'in none 106', 'in none 107', 1)]),
    ('CL8', [(O + '/headline-rows.out', 'adler_x86 ', 'adler_x87 ', 1)]),
    ('CL9', [(O + '/census-929.out', 'cited by two or more chains: 0', 'cited by two or more chains: 1', 1)]),
    ('CL10', [(O + '/late-35.out', 'LIMIT the block stepper: 5, 7, 26', 'LIMIT the block stepper: 5, 7', 1)]),
    ('CL11', [(H + '/red/run928-unpinned/score-928.out', 'CS5  HOLDS (RECORDED FALSE)', 'CS5  FALSE ', 1)]),
    ("CL11' CL12 CL13", [(H + '/regen-929.out', 'files=10 same=10 differ=0', 'files=10 same=9 differ=1', 1)]),
    ('CL12 CL13', [(H + '/regen-929.out', 'run_918 (against row918): rc=0', 'run_918 (against row918): rc=1', 1)]),
    ('CL14', [(O + '/shim-929.out', '6 of 6 hold', '5 of 6 hold', 1)])]


def main():
    if len(sys.argv) != 3 or os.path.exists(sys.argv[2]):
        print('usage: plants_929.py OUT SCRATCH   (SCRATCH must not exist)')
        return 2
    out, scratch = sys.argv[1], sys.argv[2]
    base = S.verdicts(out)
    bad = 0
    for i, (names, edits) in enumerate(PLANTS):
        t = os.path.join(scratch, 'p%02d' % i)
        shutil.copytree(out, os.path.join(t, O))
        shutil.copytree(HERE, os.path.join(t, H))
        for d in ('row926', 'row928'):
            shutil.copytree(os.path.join(S.NX, d), os.path.join(t, d))
        ok = True
        for rel, old, new, want in edits:
            p = os.path.join(t, rel)
            txt = open(p, encoding='utf-8').read()
            c = txt.count(old)
            ok = ok and c >= 1 and (want == 0 or c == want)
            open(p, 'w', encoding='utf-8').write(txt.replace(old, new) if want == 0 else txt.replace(old, new, 1))
        S.HERE, S.NX = os.path.join(t, H), t
        got = S.verdicts(os.path.join(t, O))
        flips = sorted(k for k in got if got[k] != base[k])
        ok = ok and flips == sorted(names.split())
        bad += not ok
        print('plant %-16s %-38s flips %s %s' % (names, edits[0][0], ','.join(flips) or '-', 'as named' if ok else 'NOT AS NAMED'))
    print('plants_929: %d of %d flip as named' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
