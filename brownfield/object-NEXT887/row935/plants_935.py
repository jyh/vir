#!/usr/bin/env python3
"""plants_935.py — STATUS-vir row 935: score_935 can FAIL. Each plant copies OUT, this directory and the stored row932 tree
(always from score_935's own NX, taken at import, never from a prior plant's tree) into a scratch tree, replaces one text in
each file it names (keyed by WHOLE path; `want` the exact occurrence count), re-scores, and must flip exactly the verdicts it
names. CL9 reaches CL10 and CL11; CL10 reaches CL11; no plant reaches CL11 alone (declared). CL7 and CL12 are
FALSE as recorded: their plants write the page's predicted wording into the output, and each must flip to HOLDS.

usage (from brownfield/): python3 -I -B object-NEXT887/row935/plants_935.py OUT SCRATCH   (SCRATCH must not exist)"""
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_935 as S  # noqa: E402

O, H = 'out', 'row935'
NX0 = S.NX
COL = '  %-40s %3d  %s'
PLANTS = [
    ('CL1', [(O + '/chain-logs-935.out', '== musl v1.1.2 (', '== musl v1.1.3 (', 1)]),
    ('CL2', [(O + '/chain-logs-935.out', COL % ('the spike: BF1-BF9 and its hardening', 25, '1..25'),
              COL % ('the spike: BF1-BF9 and its hardening', 25, '1..24, 26'), 1)]),
    ('CL3', [(O + '/chain-logs-935.out', COL % ('R2 dual (row 514)', 2, '47..48'), COL % ('R2 dual (row 514)', 2, '47, 49'), 1)]),
    ('CL4', [(O + '/census-selftest.out', 'PASS: 2 of 2', 'FAIL: 1 of 2', 1)]),
    ('CL5', [(O + '/uncovered-935.out', 'in none 6', 'in none 7', 1)]),
    ('CL6', [(O + '/headline-rows.out', 'adler_x86 ', 'adler_x87 ', 1)]),
    ('CL7', [(O + '/census-935.out', '8 in no span)', '10 in no span)', 1),   # FALSE -> HOLDS: the page's wording, planted
             (O + '/census-935.out', "== population: 7 distinct numbers in no span cited by a chain's own files: 0, 86,",
              "== population: 6 distinct numbers in no span cited by a chain's own files: 86,", 1),
             (O + '/census-935.out', 'bf-26..50    0 ·  1  0', 'bf-26..50    0 ·  0  ', 1)]),
    ('CL8', [(H + '/control/shim-noP.out', 'K=42 --chains 42', 'K=40 --chains 40', 1)]),
    ('CL9 CL10 CL11', [(H + '/regen-935.out', 'files=10 same=10 differ=0 extra=0\nregen_935',
                        'files=10 same=9 differ=1 extra=0\nregen_935', 1)]),
    ('CL10 CL11', [(H + '/regen-935.out', 'run_918 (against row918): rc=0', 'run_918 (against row918): rc=1', 1)]),
    ('CL12', [(O + '/late-42.out', "  LIMIT T's layer and BF5 over it: 0\n", '', 1),   # FALSE -> HOLDS: the page's wording
              (O + '/late-42.out', '1 numbers a LIMIT in 1 chains', '0 numbers a LIMIT in 0 chains', 1)]),
    ('CL13', [(O + '/shim-935.out', '6 of 6 hold', '5 of 6 hold', 1)])]


def main():
    if len(sys.argv) != 3 or os.path.exists(sys.argv[2]):
        print('usage: plants_935.py OUT SCRATCH   (SCRATCH must not exist)')
        return 2
    out, scratch = sys.argv[1], sys.argv[2]
    base = S.verdicts(out)
    bad = 0
    for i, (names, edits) in enumerate(PLANTS):
        t = os.path.join(scratch, 'p%02d' % i)
        shutil.copytree(out, os.path.join(t, O))
        shutil.copytree(HERE, os.path.join(t, H))
        shutil.copytree(os.path.join(NX0, 'row932'), os.path.join(t, 'row932'))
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
    print('plants_935: %d of %d flip as named' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
