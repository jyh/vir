#!/usr/bin/env python3
"""study_verdicts.py: the numbered rows of this layer's result pages, by verdict (table 2 of the study's summary).

  python3 -I tools/study_verdicts.py --layer DIR totals    how many rows of each verdict
  python3 -I tools/study_verdicts.py --layer DIR rows      the rows read as FALSE or PART: page, line, id, verdict, the row's text (TSV)
  python3 -I tools/study_verdicts.py --layer DIR kinds     what the FALSE and PART rows were wrong about, by STUDY-FALSE.tsv
  python3 -I tools/study_verdicts.py --selftest

A row is a table line of RESULTS-*.md (here and in s4/) whose first cell is an id: letters, then a number, then at most one letter.
Its verdict is the FIRST cell after the id that begins with one of the words of WORDS, marks of bold and code dropped.

WHAT IT DOES NOT SAY
 - It reads the first verdict word. "HOLDS, but for the count in it, which is FALSE" is a HOLDS here, so HOLDS is a ceiling.
 - Not every row is a prediction: some are planted faults, lines of a build log or a price. The last two mostly have no verdict word.
 - The word is the page author's. Nothing here checks a verdict again.
 - The kind of a row (KINDS, in STUDY-FALSE.tsv) is one reader's, by hand. The tool checks that each FALSE or PART row has one and
   that no other row has; it can not check that it is the right one.
"""
import collections, glob, os, re, sys, tempfile

ID = re.compile(r'^\**`?[A-Za-z][A-Za-z′\'-]*\d+[a-z]?`?\**$')
WORDS = [(w, k) for k, ws in (
    ('HOLDS', ('HOLDS', 'HOLD', 'HELD', 'TRUE', 'MET')),
    ('FALSE', ('FALSE', 'FALSIFIED', 'DID NOT HOLD', 'DOES NOT HOLD', 'WRONG', 'REFUTED', 'FAILED', 'FAILS', 'MISSED', 'MISS')),
    ('PART', ('HALF', 'PARTLY', 'IN PART', 'PART', 'MIXED')),
    ('NOT SCORED', ('NOT SCORED', 'UNSCORED', 'NOT RUN', 'OPEN', 'VOID')),
    ('A RECORD', ('A RECORD', 'RECORD'))) for w in ws]

# A row with several misses has the FIRST kind of this list that one of them is of. So `program` is never hidden behind `cost`.
KINDS = (
    ('program', 'what is true of the program: a premise its theorem needs, an invariant, which case can occur'),
    ('translator', 'what the translator T does with a program: accepts it or not, which fault it shows, what it changes'),
    ('size', 'a size or a number of steps of the compiled program'),
    ('proof', 'how a proof goes: green at the first build, by the named lemmas, where it fails first'),
    ('planted', 'what a planted mistake does: how many errors, at which line, of which kind, or none'),
    ('tool', 'what Lean, lake, a sanitizer or a script of the study does'),
    ('record', "the study's own files: which logs belong to a stage, which files changed, how many entries a list has"),
    ('cost', 'lines, builds, heartbeats, minutes or memory that the work took'),
    ('none', 'no missed prediction: a fault planted on purpose, the prediction was "false" and it is, or one half holds and the other was not run'),
)
SUMS = (('the program, its translation or its compiled size', ('program', 'translator', 'size')), ('how a proof or a planted mistake goes', ('proof', 'planted')),
        ('our own work', ('tool', 'record', 'cost')))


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


def kinds(rows, text):
    """(faults, counts by kind and verdict); rows as read() gives them, text the TSV's."""
    names, faults, mine = [k for k, _ in KINDS], [], {}
    for n, line in enumerate(text.split('\n'), 1):
        if not line or line.startswith('#') or line.startswith('page\t'):
            continue
        c = line.split('\t')
        if len(c) != 4 or c[2] not in names:
            faults.append('line %d: not page, id, one of the kinds, note' % n)
        elif (c[0], c[1]) in mine:
            faults.append('line %d: %s %s has a kind already' % (n, c[0], c[1]))
        else:
            mine[c[0], c[1]] = c[2]
    need = collections.Counter((r[0], r[2]) for r in rows if r[3] in ('FALSE', 'PART'))
    faults += ['two rows %s %s: one kind can not tell them apart' % k for k, v in need.items() if v > 1]
    faults += ['no kind for %s %s' % k for k in need if k not in mine]
    faults += ['a kind for %s %s, which is no FALSE or PART row' % k for k in mine if k not in need]
    return faults, collections.Counter((mine.get((r[0], r[2])), r[3]) for r in rows if r[3] in ('FALSE', 'PART'))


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
    good = 'page\tid\tkind\tnote\n' + ''.join('%s\t%s\tcost\t\n' % (f, i) for f in ('RESULTS-X.md', os.path.join('s4', 'RESULTS-Y.md')) for i in ('A2', 'A4b', 'A7'))
    for name, text, n in (('a kind for each', good, 0), ('one left out', good.replace('RESULTS-X.md\tA2\tcost\t\n', ''), 1), ('a kind for a row that HOLDS', good + 'RESULTS-X.md\tA1\tcost\t\n', 1),
                          ('an unknown kind', good.replace('A2\tcost', 'A2\tcosts', 1), 2), ('the same row twice', good + 'RESULTS-X.md\tA2\tproof\t\n', 1), ('an empty file', '', 6)):
        got = kinds(rows, text)[0]
        ok = len(got) == n
        bad += not ok
        print('%s kinds, %s: %d faults%s' % ('ok ' if ok else 'BAD', name, len(got), '' if ok else ', want %d: %r' % (n, got)))
    print('selftest: 9 arms, %d bad (A7 is a known fault of the rule: a claim cell that begins with a verdict word is taken for the verdict)' % bad)
    return 1 if bad else 0


def main(a):
    if a == ['--selftest']:
        return selftest()
    if len(a) != 3 or a[0] != '--layer' or a[2] not in ('totals', 'rows', 'kinds'):
        print(__doc__.split('\n\n')[1])
        return 64
    pages, rows = read(a[1])
    if a[2] == 'totals':
        by = collections.Counter(r[3] for r in rows)
        print('result pages %d, rows %d, pages with a row that is HOLDS, FALSE or PART %d' % (
            len(pages), len(rows), len({r[0] for r in rows if r[3] in ('HOLDS', 'FALSE', 'PART')})))
        for k, v in by.most_common():
            print('%6d  %s' % (v, k))
    elif a[2] == 'kinds':
        with open(os.path.join(a[1], 'STUDY-FALSE.tsv'), encoding='utf-8') as h:
            faults, by = kinds(rows, h.read())
        for f in faults:
            print('FAULT ' + f)
        if faults:
            print('no table: %d faults' % len(faults))
            return 1
        print(' FALSE   PART  kind')
        for k, what in KINDS:
            print('%6d %6d  %-10s %s' % (by[k, 'FALSE'], by[k, 'PART'], k, what))
        f, p = (sum(by[k, v] for k, _ in KINDS if k != 'none') for v in ('FALSE', 'PART'))
        print('%6d %6d  missed predictions (all but `none`), %d in all' % (f, p, f + p))
        for what, ks in SUMS:
            print('%6d         of them about %s (%s)' % (sum(by[k, v] for k in ks for v in ('FALSE', 'PART')), what, ', '.join(ks)))
    else:
        for r in rows:
            if r[3] in ('FALSE', 'PART'):
                print('%s\t%d\t%s\t%s\t%s' % r)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
