#!/usr/bin/env python3
"""plants_931.py — STATUS-vir row 931: score_931 can FAIL. Each plant copies OUT, this directory and the stored row930 tree
(always from score_931's own NX, never from a prior plant's tree) into a scratch tree, replaces one text in each file it names
(keyed by WHOLE path; `want` the exact occurrence count), re-scores, and must flip exactly the verdicts it names. CL9 reaches
CL10 and CL11; CL10 reaches CL11; no plant reaches CL11 alone (declared).

usage (from brownfield/): python3 -I -B object-NEXT887/row931/plants_931.py OUT SCRATCH   (SCRATCH must not exist)"""
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_931 as S  # noqa: E402

O, H = 'out', 'row931'
NX0 = S.NX
PLANTS = [
    ('CL1', [(O + '/chain-logs-931.out', '== musl v1.1.2 (', '== musl v1.1.3 (', 1)]),
    ('CL2', [(O + '/chain-logs-931.out', '  item 5 compositions (row 756)              2  655..656',
              '  item 5 compositions (row 756)              2  655, 657', 1)]),
    ('CL3', [(O + '/census-selftest.out', 'PASS: 2 of 2', 'FAIL: 1 of 2', 1)]),
    ('CL4', [(O + '/uncovered-931.out', 'in none 82', 'in none 83', 1)]),
    ('CL5', [(O + '/headline-rows.out', 'adler_x86 ', 'adler_x87 ', 1)]),
    ('CL6', [(O + '/census-931.out', 'cited by two or more chains: 0', 'cited by two or more chains: 1', 1)]),
    ('CL7', [(O + '/late-38.out', 'LIMIT the block stepper: 5, 7, 26', 'LIMIT the block stepper: 5, 7', 1)]),
    ('CL8', [(H + '/red/run930-asis/plants-930.out', 'plants_930: 11 of 12', 'plants_930: 12 of 12', 1)]),
    ('CL9 CL10 CL11', [(H + '/regen-931.out', 'files=11 same=11 differ=0 extra=0\nregen_931', 'files=11 same=10 differ=1 extra=0\nregen_931', 1)]),
    ('CL10 CL11', [(H + '/regen-931.out', 'run_918 (against row918): rc=0', 'run_918 (against row918): rc=1', 1)]),
    ('CL12', [(O + '/shim-931.out', '6 of 6 hold', '5 of 6 hold', 1)])]


def main():
    if len(sys.argv) != 3 or os.path.exists(sys.argv[2]):
        print('usage: plants_931.py OUT SCRATCH   (SCRATCH must not exist)')
        return 2
    out, scratch = sys.argv[1], sys.argv[2]
    base = S.verdicts(out)
    bad = 0
    for i, (names, edits) in enumerate(PLANTS):
        t = os.path.join(scratch, 'p%02d' % i)
        shutil.copytree(out, os.path.join(t, O))
        shutil.copytree(HERE, os.path.join(t, H))
        shutil.copytree(os.path.join(NX0, 'row930'), os.path.join(t, 'row930'))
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
    print('plants_931: %d of %d flip as named' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
