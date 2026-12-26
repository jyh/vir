#!/usr/bin/env python3
"""study_verdicts.py: the numbered rows of this layer's result pages, by verdict (table 2 of the study's summary).

  python3 -I tools/study_verdicts.py --layer DIR totals    how many rows of each verdict
  python3 -I tools/study_verdicts.py --layer DIR rows      the rows read as FALSE or PART: page, line, id, verdict, the row's text (TSV)
  python3 -I tools/study_verdicts.py --selftest

A row is a table line of RESULTS-*.md (here and in s4/) whose first cell is an id: letters, then a number, then at most one letter.
Its verdict is the FIRST cell after the id that begins with one of the words of WORDS, marks of bold and code dropped.

WHAT IT DOES NOT SAY
 - It reads the first verdict word. "HOLDS, but for the count in it, which is FALSE" is a HOLDS here, so HOLDS is a ceiling.
 - Not every row is a prediction: some are planted faults, lines of a build log or a price. The last two mostly have no verdict word.
 - The word is the page author's. Nothing here checks a verdict again.
"""
import collections, glob, os, re, sys, tempfile

ID = re.compile(r'^\**`?[A-Za-z][A-Za-z′\'-]*\d+[a-z]?`?\**$')
WORDS = [(w, k) for k, ws in (
    ('HOLDS', ('HOLDS', 'HOLD', 'HELD', 'TRUE', 'MET')),
    ('FALSE', ('FALSE', 'FALSIFIED', 'DID NOT HOLD', 'DOES NOT HOLD', 'WRONG', 'REFUTED', 'FAILED', 'FAILS', 'MISSED', 'MISS')),
    ('PART', ('HALF', 'PARTLY', 'IN PART', 'PART', 'MIXED')),
    ('NOT SCORED', ('NOT SCORED', 'UNSCORED', 'NOT RUN', 'OPEN', 'VOID')),
    ('A RECORD', ('A RECORD', 'RECORD'))) for w in ws]


def verdict(cells):
    for c in cells:
        t = re.sub(r'[*`]', '', c).strip().upper()
        for w, k in WORDS:
            if t == w or (t.startswith(w) and t[len(w)] in ' ,;:.('):
                return k
    return 'no verdict word'


def read(root):
    pages = sorted(glob.glob(os.path.join(root, 'RESULTS-*.md')) + glob.glob(os.path.join(root, 's4', 'RESULTS-*.md')))
    out = []
    for p in pages:
        with open(p, encoding='utf-8', errors='replace') as h:
            for i, line in enumerate(h, 1):
                if line.startswith('|'):
                    cells = [c.strip() for c in line.strip().strip('|').split('|')]
                    if len(cells) > 1 and ID.match(cells[0]):
                        out.append((os.path.relpath(p, root), i, re.sub(r'[*`]', '', cells[0]), verdict(cells[1:]), ' | '.join(cells[1:])))
    return pages, out


def selftest():
    page = ('| id | what | verdict |\n|---|---|---|\n| **A1** | x | **HOLDS** |\n| A2 | x | FALSE: 3, not 4 |\n| A3 | x | HOLDS, but the count is FALSE |\n'
            '| A4b | x | in part (one of two) |\n| A5 | x | 17 |\n| row | x | FALSE |\n| A6 | x | FALSEHOOD |\n| A7 | FALSE is the claim | HOLDS |\nA8 | FALSE |\n')
    want = {'A1': 'HOLDS', 'A2': 'FALSE', 'A3': 'HOLDS', 'A4b': 'PART', 'A5': 'no verdict word', 'A6': 'no verdict word', 'A7': 'FALSE'}
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, 's4'))
        for f in ('RESULTS-X.md', 's4/RESULTS-Y.md', 'NOTES-Z.md'):
            with open(os.path.join(d, f), 'w', encoding='utf-8') as h:
                h.write(page)
        pages, rows = read(d)
    bad = 0
    for f in ('RESULTS-X.md', os.path.join('s4', 'RESULTS-Y.md')):
        got = {r[2]: r[3] for r in rows if r[0] == f}
        ok = got == want
        bad += not ok
        print('%s %s%s' % ('ok ' if ok else 'BAD', f, '' if ok else ' got %r' % got))
    ok = len(pages) == 2 and len(rows) == 14
    bad += not ok
    print('%s two pages and 14 rows, the notes page not read' % ('ok ' if ok else 'BAD'))
    print('selftest: 3 arms, %d bad (A7 is a known fault of the rule: a claim cell that begins with a verdict word is taken for the verdict)' % bad)
    return 1 if bad else 0


def main(a):
    if a == ['--selftest']:
        return selftest()
    if len(a) != 3 or a[0] != '--layer' or a[2] not in ('totals', 'rows'):
        print(__doc__.split('\n\n')[1])
        return 64
    pages, rows = read(a[1])
    if a[2] == 'totals':
        by = collections.Counter(r[3] for r in rows)
        print('result pages %d, rows %d, pages with a row that is HOLDS, FALSE or PART %d' % (
            len(pages), len(rows), len({r[0] for r in rows if r[3] in ('HOLDS', 'FALSE', 'PART')})))
        for k, v in by.most_common():
            print('%6d  %s' % (v, k))
    else:
        for r in rows:
            if r[3] in ('FALSE', 'PART'):
                print('%s\t%d\t%s\t%s\t%s' % r)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
