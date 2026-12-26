#!/usr/bin/env python3
"""study_verdicts.py: the numbered rows of this layer's result pages, by verdict (table 2 of the study's summary).

  python3 -I tools/study_verdicts.py --layer DIR totals    how many rows of each verdict
  python3 -I tools/study_verdicts.py --layer DIR rows      the rows read as FALSE or PART: page, line, id, verdict, the row's text (TSV)
  python3 -I tools/study_verdicts.py --layer DIR kinds     what the FALSE and PART rows were wrong about, by STUDY-FALSE.tsv
  python3 -I tools/study_verdicts.py --layer DIR noid      the table lines that have a verdict word and no id, which are in no count
  python3 -I tools/study_verdicts.py --selftest

DIR is this folder in a full checkout; STUDY-FALSE.tsv is read from beside tools/.

A ROW is a line of RESULTS-*.md (here and in s4/) of one of two forms, marks of bold and code dropped:
 - a table line whose first cell is an id (a letter first, a digit in it, no blank: `A1`, `WS1-2`, `RD1′`, `bf-1008`), with or without a remark in
   brackets after it, or begins with one that is capitals and a number (`BF3 the lift types it`, `TO9, TO10`);
 - an item of a list that begins with an id and a verdict word (`- **S1 FALSE**`), to its end, where no table line of the page has that id.
ITS VERDICT is the first cell after the id that begins with one of the words of WORDS. But where that word is not FALSE or PART, or there is none, and a
 later cell begins with a word of FALSE, or one of MISS stands in capitals anywhere behind the id, the row is a PART: "HOLDS, but for the count, which is
 FALSE" and "THE LINES HOLD; THE COLUMN IS MISSED" are read by hand like the others, and are `none` in STUDY-FALSE.tsv where nothing was missed.

WHAT IT DOES NOT SAY
 - A miss that a row tells in small letters behind a HOLDS is a HOLDS here, so HOLDS is a ceiling. So is one told by a bare FAIL, for that is what the
   tests print in rows that hold.
 - A prediction that is scored in running text alone is in no count. Known: seven that held (RESULTS-STEPS-Z-PACKED.md, PZ6 and PZ10 to PZ13;
   RESULTS-STEPS-CARES-Z.md, NZ8 and NZ9) and two that are false in whole or in part, found by a non-author read (RESULTS-SUDO-INTAKE.md, the tail of
   SI3; RESULTS-CARES-WHOLE-X86-S3S.md, SK4 as first pinned). So the count of the missed ones is a floor.
 - Not every row is a prediction: some are planted faults, lines of a build log or a price. The last two mostly have no verdict word.
 - The word is the page author's. Nothing here checks a verdict again.
 - The kind of a row (KINDS, in STUDY-FALSE.tsv) is one reader's, by hand. The tool checks that each FALSE or PART row has one and
   that no other row has; it can not check that it is the right one.
"""
import collections, glob, os, re, sys, tempfile

ID = re.compile(r"[A-Za-z][A-Za-z0-9′'.-]*\d[A-Za-z0-9′'.-]*(?: *\([^)]{1,30}\))?$|[A-Z]+\d[A-Za-z0-9′'-]*[ ,/]")
ITEM = re.compile(r"[-*] ([A-Z][A-Za-z0-9′'-]*\d[A-Za-z0-9′'-]*) (?=[A-Z]{4})(.*)")
MISS = re.compile(r'\b(?:FALSE|FALSIFIED|MISSED|MISS|REFUTED|WRONG|FAILED|FAILS|NOT HOLD|NOT MET|PART|PARTLY|HALF|MIXED)\b')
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
    ('none', 'no missed prediction: a fault planted on purpose, the prediction was "false" and it is, one half holds and the other was not run, or the word of failure belongs to another thing than the prediction'),
)
SUMS = (('the program, its translation or its compiled size', ('program', 'translator', 'size')), ('how a proof or a planted mistake goes', ('proof', 'planted')),
        ('our own work', ('tool', 'record', 'cost')))


def plain(s):
    return re.sub(r'[*`]', '', s).strip()


def verdict(cells):
    firsts = []
    for c in cells:
        t = plain(c).upper()
        firsts += [k for w, k in WORDS if t == w or (t.startswith(w) and t[len(w)] in ' ,;:.(')][:1]
    first = firsts[0] if firsts else 'no verdict word'
    if first not in ('FALSE', 'PART') and ('FALSE' in firsts or any(MISS.search(plain(c)) for c in cells)):
        return 'PART'
    return first


def read(root):
    """(pages, rows, the table lines with a verdict word and no id); a row is page, line, id, verdict, text"""
    pages = sorted(glob.glob(os.path.join(root, 'RESULTS-*.md')) + glob.glob(os.path.join(root, 's4', 'RESULTS-*.md')))
    out, noid = [], []
    for p in pages:
        f, items, ids, item = os.path.relpath(p, root), [], set(), None
        with open(p, encoding='utf-8', errors='replace') as h:
            for i, line in enumerate(h, 1):
                m = ITEM.match(plain(line))
                if item and line.startswith('  '):
                    item[2] += ' ' + line.strip()
                    continue
                item = None
                if m and line[0] in '-*':
                    item = [i, m.group(1), m.group(2)]
                    items.append(item)
                elif line.startswith('|'):
                    cells = [c.strip() for c in line.strip().strip('|').split('|')]
                    row = (f, i, plain(cells[0]), verdict(cells[1:]), ' | '.join(cells[1:]))
                    if len(cells) > 1 and ID.match(row[2]):
                        out.append(row)
                        ids |= set(re.findall(r"[\w′'-]+", row[2]))
                    elif row[3] != 'no verdict word':
                        noid.append(row)
        for i, n, s in items:
            v = verdict([s])
            if n not in ids and v != 'no verdict word':
                out.append((f, i, n, v, s))
    return pages, out, noid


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
            '| A4b | x | in part (one of two) |\n| A5 | x | 17 |\n| row | x | FALSE |\n| A6 | x | FALSEHOOD |\n| A7 | FALSE is the claim | HOLDS |\nA8 | FALSE |\n'
            '| WS1-2 | x | **FALSE as pinned** |\n| S3B0-4c | x | HOLDS |\n| B1W5 | x | FALSIFIED |\n| RD1′ (ADDENDUM 1) | x | HELD |\n| `SK4\'\'` | x | MISSED |\n'
            '| BF3 the lift | x | FALSIFIED |\n| TO9, TO10 | HOLD | x |\n| C1 | THE LINES HOLD; THE COLUMN IS MISSED | x |\n| C2 | holds for every n | false |\n'
            '| C3 | x | HOLDS; a false statement is refused |\n| C4 | x | NOT RUN |\n| mV2 (again) | x | HOLDS |\n| C5 | x | HOLDS IN PART |\n| C6 | x | HOLDS; the lesser one FAILS |\n| C7 | x | HOLD; PRICE MISS |\n| C8 | x | HOLDS: the test prints FAIL |\n| p1 f = 1 | holds on 3 | x |\n| the plant | x |\n'
            '- **D1 FALSE** (the second\n  build)\n- **D2 HOLDS.** One error, and the statement\n  is FALSE\n- D3 HOLDS\n- D4 is FALSE\n- A1 FALSE\n- D5 HOLDS\n\n  not of the item FALSE\nD6 HOLDS\n')
    want = {'A1': 'HOLDS', 'A2': 'FALSE', 'A3': 'PART', 'A4b': 'PART', 'A5': 'no verdict word', 'A6': 'no verdict word', 'A7': 'FALSE', 'WS1-2': 'FALSE', 'S3B0-4c': 'HOLDS',
            'B1W5': 'FALSE', 'RD1′ (ADDENDUM 1)': 'HOLDS', "SK4''": 'FALSE', 'BF3 the lift': 'FALSE', 'TO9, TO10': 'HOLDS', 'C1': 'PART', 'C2': 'PART', 'C3': 'HOLDS',
            'C4': 'NOT SCORED', 'mV2 (again)': 'HOLDS', 'C5': 'PART', 'C6': 'PART', 'C7': 'PART', 'C8': 'HOLDS', 'D1': 'FALSE', 'D2': 'PART', 'D3': 'HOLDS', 'D5': 'HOLDS'}
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, 's4'))
        for f in ('RESULTS-X.md', 's4/RESULTS-Y.md', 'NOTES-Z.md'):
            with open(os.path.join(d, f), 'w', encoding='utf-8') as h:
                h.write(page)
        pages, rows, noid = read(d)
    bad = arms = 0

    def arm(name, ok, got=''):
        nonlocal bad, arms
        arms, bad = arms + 1, bad + (not ok)
        print('%s %s%s' % ('ok ' if ok else 'BAD', name, '' if ok else ' got %r' % (got,)))
    files = ('RESULTS-X.md', os.path.join('s4', 'RESULTS-Y.md'))
    for f in files:
        got = {r[2]: r[3] for r in rows if r[0] == f}
        arm(f, got == want, sorted(set(got.items()) ^ set(want.items())))
    arm('two pages, no row twice, the notes page not read', len(pages) == 2 and len(rows) == 2 * len(want), (len(pages), len(rows)))
    arm('a table line with a verdict word and no id is printed', [r[2:4] for r in noid if r[0] == files[0]] == [('row', 'FALSE'), ('p1 f = 1', 'HOLDS')], noid)
    miss = [i for i, v in want.items() if v in ('FALSE', 'PART')]
    good = 'page\tid\tkind\tnote\n' + ''.join('%s\t%s\tcost\t\n' % (f, i) for f in files for i in miss)
    for name, text, n in (('a kind for each', good, 0), ('one left out', good.replace('RESULTS-X.md\tA2\tcost\t\n', '', 1), 1), ('a kind for a row that HOLDS', good + 'RESULTS-X.md\tA1\tcost\t\n', 1),
                          ('an unknown kind', good.replace('A2\tcost', 'A2\tcosts', 1), 2), ('the same row twice', good + 'RESULTS-X.md\tA2\tproof\t\n', 1), ('an empty file', '', 2 * len(miss))):
        got = kinds(rows, text)[0]
        arm('kinds, %s: %d faults' % (name, len(got)), len(got) == n, got)
    print('selftest: %d arms, %d bad (A7 is a known fault of the rule: a claim cell that begins with a verdict word is taken for the verdict)' % (arms, bad))
    return 1 if bad else 0


def main(a):
    if a == ['--selftest']:
        return selftest()
    if len(a) != 3 or a[0] != '--layer' or a[2] not in ('totals', 'rows', 'kinds', 'noid'):
        print(__doc__.split('\n\n')[1])
        return 64
    pages, rows, noid = read(a[1])
    if a[2] == 'totals':
        by = collections.Counter(r[3] for r in rows)
        print('result pages %d, rows %d, pages with a row that is HOLDS, FALSE or PART %d' % (
            len(pages), len(rows), len({r[0] for r in rows if r[3] in ('HOLDS', 'FALSE', 'PART')})))
        for k, v in by.most_common():
            print('%6d  %s' % (v, k))
        print('table lines with a verdict word and no id, in no count above: %d' % len(noid))
    elif a[2] == 'kinds':
        with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'STUDY-FALSE.tsv'), encoding='utf-8') as h:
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
        for r in noid if a[2] == 'noid' else rows:
            if a[2] == 'noid' or r[3] in ('FALSE', 'PART'):
                print('%s\t%d\t%s\t%s\t%s' % r)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
