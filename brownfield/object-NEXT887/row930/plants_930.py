#!/usr/bin/env python3
"""plants_930.py — STATUS-vir row 930: score_930 can FAIL. Each plant copies OUT and the stored files score_930 reads into a
scratch tree, replaces one text in each file it names (keyed by WHOLE path; `want` is the exact occurrence count required, 0
for any count with every occurrence replaced), re-scores, and must flip exactly the verdicts it names. CL10 reaches CL11 and
CL12 (CL11 reads run_929's line) and CL11 reaches CL12 (CL12 is CL11 plus a name test): their plants name those sets. No plant
reaches CL12 alone (a DIFFERS line naming a mutant moves CL11's eleven lines too).

usage (from brownfield/): python3 -I -B object-NEXT887/row930/plants_930.py OUT SCRATCH   (SCRATCH must not exist)"""
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_930 as S  # noqa: E402

O, H = 'out', 'row930'
NX0 = S.NX   # score_930's own NX: every plant copies row929 from here, never from a prior plant's tree (S.NX is reassigned)
PLANTS = [
    ('CL1', [(O + '/chain-logs-930.out', '== musl v1.1.2 (', '== musl v1.1.3 (', 1)]),
    ('CL2', [(O + '/chain-logs-930.out', '  size main side (row 728)                   3  462, 464..465',
              '  size main side (row 728)                   3  462, 464..466', 1)]),
    ('CL3', [(O + '/chain-logs-930.out', 'bf-470..bf-472 (3 numbers), 3 attributed', 'bf-470..bf-472 (3 numbers), 2 attributed', 1)]),
    ('CL4', [(O + '/census-selftest.out', 'PASS: 2 of 2', 'FAIL: 1 of 2', 1)]),
    ('CL5', [(O + '/uncovered-930.out', 'in none 90', 'in none 91', 1)]),
    ('CL6', [(O + '/headline-rows.out', 'adler_x86 ', 'adler_x87 ', 1)]),
    ('CL7', [(O + '/census-930.out', 'cited by two or more chains: 0', 'cited by two or more chains: 1', 1)]),
    ('CL8', [(O + '/late-37.out', 'LIMIT the block stepper: 5, 7, 26', 'LIMIT the block stepper: 5, 7', 1)]),
    ('CL9', [(H + '/red/run929-asis/shim-929.out', 'R2 K=38', 'R2 K=36', 1)]),
    ('CL10 CL11 CL12', [(H + '/regen-930.out', 'files=10 same=10 differ=0 extra=0\nregen_930', 'files=10 same=9 differ=1 extra=0\nregen_930', 1)]),
    ('CL11 CL12', [(H + '/regen-930.out', 'run_918 (against row918): rc=0', 'run_918 (against row918): rc=1', 1)]),
    ('CL13', [(O + '/shim-930.out', '6 of 6 hold', '5 of 6 hold', 1)])]


def main():
    if len(sys.argv) != 3 or os.path.exists(sys.argv[2]):
        print('usage: plants_930.py OUT SCRATCH   (SCRATCH must not exist)')
        return 2
    out, scratch = sys.argv[1], sys.argv[2]
    base = S.verdicts(out)
    bad = 0
    for i, (names, edits) in enumerate(PLANTS):
        t = os.path.join(scratch, 'p%02d' % i)
        shutil.copytree(out, os.path.join(t, O))
        shutil.copytree(HERE, os.path.join(t, H))
        shutil.copytree(os.path.join(NX0, 'row929'), os.path.join(t, 'row929'))   # the stored tree, never a planted one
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
    print('plants_930: %d of %d flip as named' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
