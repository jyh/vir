#!/usr/bin/env python3
"""plants_926.py — STATUS-vir row 926: each plant mutates ONE input of score_926 in memory (no file is written) and must move
exactly the verdicts it names, against the unplanted run. A plant that moves nothing, or more than it names, fails.

usage (from brownfield/): python3 -I -B object-NEXT887/row926/plants_926.py OUTDIR"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_926 as S  # noqa: E402


def line_sub(old, new, count=1):
    def f(lines):
        hits = [i for i, l in enumerate(lines) if l == old]
        if len(hits) != count:
            raise SystemExit('plants_926: %r matched %d lines, not %d' % (old, len(hits), count))
        return [new if l == old else l for l in lines]
    return f


def stage(name, n, runs):
    return '  %-40s %3d  %s' % (name, n, runs)


def chain(f):
    return ('chain-logs-926.out', f)


PLANTS = [
    ('P1 chain 27 reads 5', [chain(line_sub(stage('stepper (row 532)', 6, '87..92'), stage('stepper (row 532)', 5, '87..91')))],
     ['CL2']),
    ('P2 bf-115 at value 3 (the pin\'s split)',
     [chain(line_sub(stage('value 1, len 1 (row 534)', 6, '106..110, 115'), stage('value 1, len 1 (row 534)', 5, '106..110'))),
      chain(line_sub(stage('value 3, the NMAX loops (row 534)', 2, '116..117'),
                     stage('value 3, the NMAX loops (row 534)', 3, '115..117')))], ['CL3', 'CL7']),
    ('P3 strlcpy V1 takes bf-143',
     [chain(line_sub(stage('value V1 (row 540)', 2, '141..142'), stage('value V1 (row 540)', 3, '141..143'))),
      chain(line_sub(stage('value V2 (row 540)', 5, '143..147'), stage('value V2 (row 540)', 4, '144..147')))], ['CL4']),
    ('P4 D6 intake takes bf-166',
     [chain(line_sub(stage('D6 intake (row 548)', 0, ''), stage('D6 intake (row 548)', 1, '166'))),
      chain(line_sub(stage('D6 safety (row 548)', 5, '166..170'), stage('D6 safety (row 548)', 4, '167..170')))],
     ['CL5']),
    ('P5 crc32 native check takes bf-191',
     [chain(line_sub(stage('native check (row 560)', 0, ''), stage('native check (row 560)', 1, '191'))),
      chain(line_sub(stage('T global: the original (row 557)', 1, '191'), stage('T global: the original (row 557)', 0, '')))],
     ['CL6']),
    ('P6 every OWNED BY line removed', [chain(lambda L: [l for l in L if 'OWNED BY' not in l])], ['CL1', 'CL8']),
    ('P7 an old stage line moved', [chain(lambda L: [l.replace('  L2 S1      ', '  L2 S1  x   ', 1) if l.startswith('  L2 S1 ')
                                                     else l for l in L])], ['CL8']),
    ('P8 a headline theorem gains a label', [('headline-rows.out', lambda L: [L[0] + '; X'] + L[1:])], ['CL11']),
    ('P9 coverage reads 161', [('uncovered-926.out', lambda L: [L[0].replace('in none 160: 1..50, 86,', 'in none 161: 1..50, 86, 87,')])],
     ['CL12']),
    ('P10 a forms_925 selftest arm lost', [('forms-925-selftest.out', lambda L: ['SELFTEST FAIL: 3 of 4 arms'])], ['CL13']),
    ('P11 the red census read 26 chains', [('red/census-925.out', lambda L: [L[0].replace('31 chains', '26 chains')] + L[1:])],
     ['CL10']),
    ('P12 the red uncovered equals the stored one', [('red/uncovered-924.out', lambda L: S.default_read(
        os.path.join(S.S924, 'uncovered-924.out')))], ['CL9']),
    ('P13 the red census moved section D', [('red/census-925.out', lambda L: L[:-1] + [L[-1] + ' x'])], ['CL10']),
]


def main(outdir):
    base = S.verdicts(outdir)
    ok = 0
    for name, muts, want in PLANTS:
        # each plant names ONE file by its whole path: `red/X` is this row's receipt, anything else the run's OUTDIR/X (a
        # suffix match also hit row924/headline-rows.out, so both sides moved alike and P8 moved nothing)
        table = {}
        for rel, f in muts:
            p = os.path.join(S.RED, rel[4:]) if rel.startswith('red/') else os.path.join(outdir, rel)
            table.setdefault(os.path.realpath(p), []).append(f)

        def read(p, table=table):
            lines = S.default_read(p)
            for f in table.get(os.path.realpath(p), []):
                lines = f(lines)
            return lines
        v = S.verdicts(outdir, read)
        moved = [k for k in S.RECORDED if v[k] != base[k]]
        good = moved == want
        ok += good
        print('%-44s MOVED=%s want=%s %s' % (name, moved, want, 'MOVED as named' if good else 'NOT AS NAMED'))
    print('plants_926: %d of %d plants move exactly their named predictions' % (ok, len(PLANTS)))
    return 0 if ok == len(PLANTS) else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: plants_926.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
