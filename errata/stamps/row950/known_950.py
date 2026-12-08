#!/usr/bin/env python3
"""known_950.py OUT BASE_TSV [HEAD_TSV]: write KNOWN-STAMPS.tsv from row 950's hand reading.

BASE_TSV is the census at ab5ce11b (row950/census-ab5ce11b.tsv). Every LATER or AUTHOR-ONLY row there must be in HAND below,
keyed by (file, line, token) at ab5ce11b, and every HAND key must be such a row; otherwise this exits 1 and names the row.
HEAD_TSV (optional) is a census at a later rev: its flagged rows under errata/stamps/ (the census's own pages, whose worked
examples are times on other days) are listed by construction (path prefix), and any other flagged row there that is not
already keyed by (file, token, context) exits 1, because it is a new finding or a new false reading and must be read by hand.
"""
import csv, sys

PE1, IE1, DE3 = 'P-E1', 'I-E1', 'D-E3'
PE2 = 'P-E2'
SE1, SE2, SE3 = 'S-E1', 'S-E2', 'S-E3'
NAF_MK = 'NOT-A-FINDING: a 2026-11-25 time (the S1 posts, @111,482,986 and @111,488,978) read on the commit date, 11-27'
NAF_A21 = 'NOT-A-FINDING: 11-06 09:11 (the MetaPRL post of 09:11:06); the nearest date on the line is a plan date, 11-08'
NAF_QUOTE = 'NOT-A-FINDING: a quoted 11-02 to 11-06 commit or stamp time, read on the erratum commit date'
NAF_F36 = 'NOT-A-FINDING: 2026-12-03 15:35 PST; the date is on the line, beyond the 40-character window'
NAF_AMEND = 'NOT-A-FINDING: the committer time is after the reading (the commit was amended after its author time)'

HAND = {
    ('predictions/PREDICTIONS-amend-12.md', 3, '12:1x'): PE1,
    ('predictions/PREDICTIONS-amend-14.md', 3, '18:0x'): PE1,
    ('predictions/PREDICTIONS-amend-15.md', 3, '18:2x'): PE1,
    ('predictions/PREDICTIONS-amend-18.md', 12, '18:3x'): PE1,
    ('predictions/PREDICTIONS-amend-19.md', 3, '18:4x'): PE1,
    ('inputs/router-inputs.md', 65, '00:4x'): IE1,
    ('inputs/program2-inputs.md', 5, '02:1x'): IE1,
    ('compiler/DECLARATIONS-MK.md', 186, '10:50'): DE3,
    ('predictions/PREDICTIONS-amend-1.md', 1, '00:1x'): PE2,
    ('predictions/PREDICTIONS-amend-2.md', 1, '00:3x'): PE2,
    ('predictions/PREDICTIONS-amend-3.md', 1, '00:3x'): PE2,
    ('predictions/PREDICTIONS-amend-3.md', 4, '00:4x'): PE2,
    ('predictions/PREDICTIONS-amend-4.md', 1, '00:4x'): PE2,
    ('predictions/PREDICTIONS-amend-5.md', 1, '01:2x'): PE2,
    ('predictions/PREDICTIONS-amend-6.md', 1, '02:0x'): PE2,
    ('RESULTS-1.md', 1, '00:4x'): SE1,
    ('RESULTS-1.md', 25, '00:5x'): SE1,
    ('RESULTS-1.md', 32, '01:1x'): SE1,
    ('RESULTS-1.md', 45, '01:2x'): SE1,
    ('RESULTS-1.md', 52, '02:4x'): SE1,
    ('RESULTS-1.md', 55, '01:4x'): SE1,
    ('RESULTS-2.md', 1, '02:4x'): SE1,
    ('RESULTS-2.md', 6, '01:2x'): SE1,
    ('RESULTS-2.md', 6, '01:4x'): SE1,
    ('RESULTS-2.md', 38, '03:1x'): SE1,
    ('errata/ERRATA.md', 17, '02:0x'): SE1,
    ('RESULTS-10.md', 126, '15:0x'): SE2,
    ('l4/RESULTS-10-METAPRL-FRAME.md', 134, '22:1x'): SE3,
    ('compiler/DECLARATIONS-MK.md', 96, '20:51'): NAF_MK,
    ('compiler/DECLARATIONS-MK.md', 96, '21:15'): NAF_MK,
    ('compiler/DECLARATIONS-MK.md', 96, '21:33'): NAF_MK,
    ('compiler/DECLARATIONS-MK.md', 97, '20:51'): NAF_MK,
    ('predictions/PREDICTIONS-amend-21.md', 13, '09:11'): NAF_A21,
    ('errata/ERRATA-PREDICTIONS.md', 8, '12:1x'): NAF_QUOTE,
    ('errata/ERRATA-PREDICTIONS.md', 8, '12:04:00'): NAF_QUOTE,
    ('errata/ERRATA-PREDICTIONS.md', 8, '06:41:22'): NAF_QUOTE,
    ('errata/ERRATA-PREDICTIONS.md', 8, '10:13:15'): NAF_QUOTE,
    ('FINDINGS.md', 36, '15:35'): NAF_F36,
    ('RESULTS-17.md', 32, '05:14'): NAF_AMEND,
    ('RESULTS-17.md', 223, '05:16'): NAF_AMEND,
    ('RESULTS-17.md', 225, '05:14'): NAF_AMEND,
    ('RESULTS-6.md', 53, '06:46'): NAF_AMEND,
    ('RESULTS-6.md', 53, '06:49'): NAF_AMEND,
    ('l1/STAGE-L1-LEAN.md', 58, '06:38'): NAF_AMEND,
    ('object-L1/OBJECT-L1.md', 3, '17:4x'): NAF_AMEND,
    ('predictions/PREDICTIONS-amend-13.md', 3, '17:4x'): NAF_AMEND,
}
NAF_DE3 = 'NOT-A-FINDING: a quoted 2026-11-28 time (D-E3), read on the erratum commit date'
# Flagged rows of a LATER census (HEAD_TSV) outside the census's own pages, read by hand; keyed by (file, line, token) at 29aff9d7.
HEAD_HAND = {
    ('errata/ERRATA-DECLARATIONS.md', 43, '10:49:22'): NAF_DE3,
    ('errata/ERRATA-DECLARATIONS.md', 43, '10:47:37'): NAF_DE3,
    ('errata/ERRATA-DECLARATIONS.md', 44, '10:50'): NAF_DE3,
    ('errata/ERRATA-DECLARATIONS.md', 45, '10:53:19'): NAF_DE3,
}
FLAG = ('LATER', 'AUTHOR-ONLY')
OWN = 'errata/stamps/'
NAF_OWN = "NOT-A-FINDING: the census's own page (worked examples are times on other days)"


def rows(path):
    with open(path, encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))


def main():
    out, base = sys.argv[1], sys.argv[2]
    head = sys.argv[3] if len(sys.argv) > 3 else None
    bad = 0
    known, seen = {}, set()
    for r in rows(base):
        if r['verdict'] not in FLAG:
            continue
        k = (r['file'], int(r['line']), r['token'])
        if k not in HAND:
            print(f'UNMAPPED {k} {r["verdict"]}')
            bad += 1
            continue
        seen.add(k)
        known[(r['file'], r['token'], r['ctx'])] = HAND[k]
    for k in HAND:
        if k not in seen:
            print(f'STALE {k}')
            bad += 1
    own = 0
    if head:
        for r in rows(head):
            if r['verdict'] not in FLAG:
                continue
            key = (r['file'], r['token'], r['ctx'])
            if key in known:
                continue
            if r['file'].startswith(OWN):
                known[key] = NAF_OWN
                own += 1
            elif (r['file'], int(r['line']), r['token']) in HEAD_HAND:
                known[key] = HEAD_HAND[(r['file'], int(r['line']), r['token'])]
            else:
                print(f'NEW {r["file"]}:{r["line"]} {r["token"]} {r["verdict"]}')
                bad += 1
    with open(out, 'w', encoding='utf-8') as f:
        f.write('file\ttoken\tctx\tlabel\n')
        for (fi, tok, ctx), lab in sorted(known.items()):
            f.write(f'{fi}\t{tok}\t{ctx}\t{lab}\n')
    labs = {}
    for lab in known.values():
        labs[lab.split(':')[0]] = labs.get(lab.split(':')[0], 0) + 1
    print(f'KNOWN {len(known)} rows (hand {len(seen)} of {len(HAND)}, own pages {own}): '
          + ' '.join(f'{k}={v}' for k, v in sorted(labs.items())))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
