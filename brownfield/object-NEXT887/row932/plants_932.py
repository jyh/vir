#!/usr/bin/env python3
"""plants_932.py — STATUS-vir row 932: score_932 can FAIL. Each plant copies OUT, this directory and the stored row931 tree
(always from score_932's own NX, taken at import, never from a prior plant's tree) into a scratch tree, replaces one text in
each file it names (keyed by WHOLE path; `want` the exact occurrence count), re-scores, and must flip exactly the verdicts it
names. CL9 reaches CL10 and CL11; CL10 reaches CL11; no plant reaches CL11 alone (declared).

usage (from brownfield/): python3 -I -B object-NEXT887/row932/plants_932.py OUT SCRATCH   (SCRATCH must not exist)"""
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_932 as S  # noqa: E402

O, H = 'out', 'row932'
NX0 = S.NX
COL = '  %-40s %3d  %s'
PLANTS = [
    ('CL1', [(O + '/chain-logs-932.out', '== musl v1.1.2 (', '== musl v1.1.3 (', 1)]),
    ('CL2', [(O + '/chain-logs-932.out', COL % ('H1 whole', 3, '997..999'), COL % ('H1 whole', 3, '997, 999, 1000'), 1)]),
    ('CL3', [(O + '/chain-logs-932.out', COL % ('P5d dn_item5', 2, '1017..1018'), COL % ('P5d dn_item5', 2, '1017, 1019'), 1)]),
    ('CL4', [(O + '/census-selftest.out', 'PASS: 2 of 2', 'FAIL: 1 of 2', 1)]),
    ('CL5', [(O + '/uncovered-932.out', 'in none 56', 'in none 57', 1)]),
    ('CL6', [(O + '/headline-rows.out', 'adler_x86 ', 'adler_x87 ', 1)]),
    ('CL7', [(O + '/census-932.out', 'cited by two or more chains: 0', 'cited by two or more chains: 1', 1)]),
    ('CL8', [(H + '/control/shim-noP.out', 'K=40 --chains 40', 'K=38 --chains 38', 1)]),
    ('CL9 CL10 CL11', [(H + '/regen-932.out', 'files=10 same=10 differ=0 extra=0\nregen_932',
                        'files=10 same=9 differ=1 extra=0\nregen_932', 1)]),
    ('CL10 CL11', [(H + '/regen-932.out', 'run_918 (against row918): rc=0', 'run_918 (against row918): rc=1', 1)]),
    ('CL12', [(O + '/late-40.out', 'LIMIT the block stepper: 5, 7, 26', 'LIMIT the block stepper: 5, 7', 1)]),
    ('CL13', [(O + '/shim-932.out', '6 of 6 hold', '5 of 6 hold', 1)])]


def main():
    if len(sys.argv) != 3 or os.path.exists(sys.argv[2]):
        print('usage: plants_932.py OUT SCRATCH   (SCRATCH must not exist)')
        return 2
    out, scratch = sys.argv[1], sys.argv[2]
    base = S.verdicts(out)
    bad = 0
    for i, (names, edits) in enumerate(PLANTS):
        t = os.path.join(scratch, 'p%02d' % i)
        shutil.copytree(out, os.path.join(t, O))
        shutil.copytree(HERE, os.path.join(t, H))
        shutil.copytree(os.path.join(NX0, 'row931'), os.path.join(t, 'row931'))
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
    print('plants_932: %d of %d flip as named' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
