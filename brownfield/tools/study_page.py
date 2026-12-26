#!/usr/bin/env python3
"""study_page.py: every number of sections 1 to 3 of STUDY-SUMMARY.md, held to the tools that print them.

  python3 -I tools/study_page.py --layer DIR check     the page's tables and sentences against the tools; then the numbers that no tool prints
  python3 -I tools/study_page.py --layer DIR tables    the three tables, as the page has to have them
  python3 -I tools/study_page.py --selftest

DIR is this folder in a full checkout. The page, the STUDY-*.tsv files and the other study_*.py are read from beside this tool.

`check` runs study_cost.py (totals, prices, charges), study_says.py (totals), study_verdicts.py (totals, kinds) and study_overflow.py (check), and builds from what they
print the three tables and the sentences of PHRASES below. Each must stand in the page, word for word (white space made one blank).
A number that was typed wrong, or that a tool has changed since, is a FAULT. So is a STUDY-CHARGES.tsv that is not what study_cost.py prints.

WHAT IT DOES NOT SAY
 - That a sentence without a number is true, or that a right number stands beside the right words: the words of PHRASES are the author's.
 - Numbers of the prose that no phrase holds are printed at the end, with their line, and are no fault: dates, sizes that the theorems
   state, the quoted prices. They are for a reader.
"""
import concurrent.futures, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def run(tool, layer, mode):
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, tool), '--layer', layer, mode], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit('REFUSED: %s %s ended with rc %d: %s' % (tool, mode, r.returncode, (r.stdout + r.stderr)[-300:]))
    return r.stdout


def outputs(layer):
    calls = {'totals': ('study_cost.py', layer, 'totals'), 'prices': ('study_cost.py', layer, 'prices'), 'verdicts': ('study_verdicts.py', layer, 'totals'),
             'kinds': ('study_verdicts.py', layer, 'kinds'), 'overflow': ('study_overflow.py', layer, 'check'), 'says': ('study_says.py', layer, 'totals'),
             'charges': ('study_cost.py', layer, 'charges')}
    with concurrent.futures.ThreadPoolExecutor(len(calls)) as pool:
        jobs = {k: pool.submit(run, *c) for k, c in calls.items()}
        o = {k: j.result() for k, j in jobs.items()}
    with open(os.path.join(ROOT, 'STUDY-CHARGES.tsv'), encoding='utf-8') as h:
        o['the file STUDY-CHARGES.tsv'] = h.read()
    return o


def tables(o):
    price = ['| job | priced | made | | the price before it |', '|---|---|---|---|---|']
    for l in o['prices'].split('\n'):
        c = l.split('\t')
        if len(c) == 9 and c[0] != 'job':
            price.append('| %s | %s | %s | %s | %s |' % (c[0], c[2], c[3], c[6], '%s: %s' % (c[7], c[8]) if c[7] != '-' else ''))
    kinds = ['| kind | what it was wrong about | false | in part |', '|---|---|---|---|']
    for m in re.finditer(r'^ *(\d+) +(\d+)  (\w+) +(.*)$', o['kinds'], re.M):
        if m.group(3) != 'missed':
            kinds.append('| `%s` | %s | %s | %s |' % (m.group(3), m.group(4), m.group(1), m.group(2)))
    return {'PRICES': '\n'.join(price), 'KINDS': '\n'.join(kinds), 'OVERFLOW': o['overflow'].split('\n\n')[0]}


# (which output, a pattern in it, the sentence of the page: {0}, {1} ... are the pattern's groups, written with a comma at the thousands)
PHRASES = [
    ('totals', r'theorems (\d+) in (\d+) modules', '**{0} theorems in {1} files:**'),
    ('totals', r'logs (\d+) = charged (\d+) \(green (\d+), red (\d+), no verdict (\d+)\) \+ uncharged (\d+) ', 'There are {0} logged builds.'),
    ('totals', r'logs (\d+) = charged (\d+) \(green (\d+), red (\d+), no verdict (\d+)\) \+ uncharged (\d+) ', '{1} are charged ({2} green, {3} red, {4} without a verdict), and {5} belong to none'),
    ('totals', r'theorems (\d+) in (\d+) modules.*\n.*\nbuilds for a module: median (\d+), largest (\d+), with 3 or fewer (\d+) of.*\nmodules with no build of their own: (\d+) ',
     'For a file the median is {2} builds and the largest is {3}; {4} of the {1} took 3 or fewer, and {5} of these has none'),
    ('totals', r'for every program: (\d+)\n.*land: (\d+)\n.*of the study: (\d+) in (\d+) modules; builds for a module: median (\d+), largest \d+, with 3 or fewer (\d+)',
     '{2} of them are about these programs, in {3} files (median {4}; {5} took 3 or fewer); {1} are about two probes of a few lines, `u32_add` and `land`, and {0} about the compiler itself, for every program.'),
    ('prices', r'# jobs (\d+), priced (\d+) to (\d+) builds in sum, made (\d+)', '**{0} jobs had a price and end in a listed theorem.**'),
    ('prices', r'# jobs (\d+), priced (\d+) to (\d+) builds in sum, made (\d+)', 'In sum {1} to {2} builds were priced and {3} were made'),
    ('prices', r'# theorems: (\d+) end a priced job, (\d+) have no price', 'They end in {0} of the 94 theorems. For the last step to the other {1} we found no range and no plain number, at most a ceiling'),
    ('prices', r'# stages before an unpriced last step that had a price of their own: (\d+), inside (\d+), over 0, under 0\n', 'We know of {0} stages before such a last step that had a range of their own, and {1} of them ended inside it'),
    ('prices', r'# jobs whose price had replaced an earlier one: (\d+)', 'For {0} jobs it had replaced an earlier one (last column).'),
    ('prices', r'# jobs with a plain number for a price: (\d+), that took just so many (\d+), more (\d+), fewer 0\n', 'For {0} jobs the price is a plain number and not a range: {1} took just so many builds, {2} took more.'),
    ('prices', r'# by the price: inside (\d+), over (\d+), under (\d+)', '{0} ended inside their range, {1} over it, {2} under it.'),
    ('prices', r'# by the first price written: inside (\d+), over (\d+), under (\d+)', 'By the first price that was written it would be {0} inside, {1} over, {2} under.'),
    ('prices', r'the whole of ares_create_query\t\S+\t(\d+) to (\d+)\t(\d+)\t', 'the whole of `ares_create_query`: {0} to {1} builds were priced and {2} made'),
    ('says', r'a run that ends in a value: (\d+)', '**What the 94 say.** {0} of them begin with a run:'),
    ('says', r'lack of room: (\d+), of them without a run 0\n.* overflow too: (\d+), of them without the stop for lack of room 0\n',
     '{0} of these let the code stop for lack of room instead, {1} of them also at an arithmetic overflow.'),
    ('says', r'neither a run nor a stop: (\d+), of them with a bound on the steps (\d+)',
     'The other {0} ask for no run: given room enough, the x86 code comes to its answer, in {1} of them within a number of steps that the theorem states.'),
    ('says', r'(?s)lack of room: (\d+), .*have a stronger form: (\d+)', 'For {1} of the {0} there is a second theorem with neither the run nor the stop'),
    ('says', r'stands in memory: (\d+), nothing of memory (\d+)',
     '{0} of the 94 say what stands in memory afterwards, at least in the buffers that the program writes; the other {1} say nothing of memory.'),
    ('says', r'theorems of STUDY-OVERFLOW.tsv: (\d+), among the listed 0, with a run or a stop for lack of room 0\n',
     'The {0} theorems of this table are others than the 94 of section 1. None of the {0} begins with a run of our intermediate language or lets the code stop for lack of room.'),
    ('verdicts', r'result pages (\d+), rows (\d+),', 'The {0} result pages have {1} numbered rows'),
    ('verdicts', r'a verdict word and no id, in no count above: (\d+)', '{0} more table lines have such a word and no number of their own'),
    ('verdicts', r'(?s)(?=.*?(\d+)  HOLDS\n)(?=.*?(\d+)  FALSE\n)(?=.*?(\d+)  PART\n)(?=.*?(\d+)  NOT SCORED\n)(?=.*?(\d+)  A RECORD\n)(?=.*?(\d+)  no verdict word\n)',
     '{0} hold, {1} are false, {2} hold in part, {3} are not scored, {4} are records, and {5} have no word of a verdict.'),
    ('verdicts', r'(\d+)  HOLDS\n', '**Read {0} as a ceiling:**'),
    ('verdicts', r'(\d+)  HOLDS\n', 'as {0} is a ceiling.'),
    ('kinds', r'(?s)(\d+) +(\d+)  none .*?, (\d+) in all', '**{2} are:**'),
    ('kinds', r'(\d+) in all\n +(\d+) .*\n +(\d+) .*\n +(\d+) ', '**{3} of the {0} are about our own work** (`tool`, `record`, `cost`), {2} about how a proof or a planted mistake would go, and **{1} about the program, its translation or its compiled size.**'),
    ('kinds', r', (\d+) in all', 'And {0} is a floor,'),
]


def flat(s):
    return ' '.join(s.split())


def check(page, o):
    bad, text, held = [], flat(page), []
    for name, t in tables(o).items():
        if t.count('\n') < 2:
            bad.append('the tools print no table %s' % name)
        elif t not in page:
            have = [l for l in t.split('\n') if l not in page]
            bad.append('the table %s is not the tools\' own: %s' % (name, have[0][:140] if have else 'its lines stand apart'))
        elif page[page.index(t) + len(t):].startswith('\n|'):
            bad.append('the table %s has a line on the page that is not the tools\'' % name)
    if not o['charges'] or o['charges'] != o['the file STUDY-CHARGES.tsv']:
        bad.append('STUDY-CHARGES.tsv is not what study_cost.py charges prints')
    for src, pat, words in PHRASES:
        m = re.search(pat, o[src])
        if not m:
            bad.append('the output `%s` has no place for: %s' % (src, words[:70]))
            continue
        want = words.format(*['{:,}'.format(int(g)) for g in m.groups()])
        held.append(want)
        if want not in text:
            bad.append('the page does not say: %s' % want)
    # the words "none" and "false or in part" are sums of two columns
    m = re.search(r'(\d+) +(\d+)  none ', o['kinds'])
    n = re.search(r'(\d+) +(\d+)  missed', o['kinds'])
    if m and n:
        a, b = int(m.group(1)) + int(m.group(2)), sum(map(int, m.groups() + n.groups()))
        want = 'All %d rows that read as false or in part were read one by one. %d of them are no missed predictions.' % (b, a)
        held.append(want)
        if want not in text:
            bad.append('the page does not say: %s' % want)
    m = re.search(r'(\d+) +(\d+)  program ', o['kinds'])
    want = 'The %d of the kind `program`:' % sum(map(int, m.groups())) if m else '(no count of the kind `program`)'
    held.append(want)
    if want not in text:
        bad.append('the page does not say: %s' % want)
    left = []
    part = re.search(r'^## 1\..*?(?=^## 4\.)', page, re.S | re.M)
    if not part:
        bad.append('the page has no sections 1 to 3')
    else:
        base = page[:part.start()].count('\n')
        for i, l in enumerate(part.group(0).split('\n'), base + 1):
            if l.startswith('|') or l.startswith('#'):
                continue
            s = flat(l)
            for h in held:
                s = s.replace(h, ' ')
            s = re.sub(r'`[^`]*`|CVE-\d+-\d+|bf-\d+|\b[A-Z]{2,4}\d+\b', ' ', s)
            ns = re.findall(r'(?<![\w.^])\d[\d,.^]*(?<![,.])', s)
            if ns:
                left.append((i, ns))
    return bad, left, len(held)


def selftest():
    o = {'totals': 'theorems 9 in 8 modules, 0 without\nlogs 1572 = charged 7 (green 3, red 3, no verdict 1) + uncharged 5 (green\nbuilds for a module: median 2, largest 6, with 3 or fewer 4 of 8\nmodules with no build of their own: 1 (M)\n'
                   'theorems about the compiler itself, for every program: 1\ntheorems about two probes of a few lines, u32_add and land: 2\n'
                   'theorems about the programs of the study: 6 in 5 modules; builds for a module: median 3, largest 6, with 3 or fewer 2 of 5\n',
         'prices': 'job\tpage\tpriced\tbuilds\tgreen\tred\tverdict\tfirst_price\tagainst_it\nthe whole of ares_create_query\tP.md\t2 to 5\t9\t1\t8\tover\t1 to 9\tinside\n'
                   '# theorems: 65 end a priced job, 29 have no price for their last step\n# stages before an unpriced last step that had a price of their own: 4, inside 4, over 0, under 0\n# jobs whose price had replaced an earlier one: 7\n# jobs with a plain number for a price: 8, that took just so many 6, more 2, fewer 0\n# jobs 1, priced 2 to 5 builds in sum, made 9\n# by the price: inside 0, over 1, under 0\n# by the first price written: inside 1, over 0, under 0\n',
         'verdicts': 'result pages 4, rows 1234, pages\n  1200  HOLDS\n    20  no verdict word\n     5  FALSE\n     4  PART\n     3  NOT SCORED\n     2  A RECORD\ntable lines with a verdict word and no id, in no count above: 6\n',
         'kinds': ' FALSE   PART  kind\n     1      1  program    what is true\n     4      3  cost       lines\n     1      0  none       no miss\n     5      4  missed predictions (all but `none`), 9 in all\n'
                  '     2         of them about the program (x)\n     0         of them about how\n     7         of them about our own\n',
         'overflow': '| program |\n|---|\n| c |\n\n1 theorems', 'charges': 'M\t1\n', 'the file STUDY-CHARGES.tsv': 'M\t1\n',
         'says': 'listed theorems: 9\nbegin with a run that ends in a value: 6\nallow a stop for lack of room: 5, of them without a run 0\nallow a stop at an overflow too: 2, of them without the stop for lack of room 0\n'
                 'have neither a run nor a stop: 3, of them with a bound on the steps 2\nof those with a run and a stop, have a stronger form: 4\nsay what stands in memory: 1, nothing of memory 8\n'
                 'theorems of STUDY-OVERFLOW.tsv: 13, among the listed 0, with a run or a stop for lack of room 0\n'}
    t = tables(o)
    page = '\n'.join(['# t', '## 1. a', '**9 theorems in 8 files:** There are 1,572 logged builds. 7 are charged (3 green, 3 red, 1 without a verdict), and 5 belong to none',
                      'For a file the median is 2 builds and the largest is 6; 4 of the 8 took 3 or fewer, and 1 of these has none. 6 of them are about these programs, in 5 files (median 3; 2 took 3 or fewer); 2 are about two probes of a few lines, `u32_add` and `land`, and 1 about the compiler itself, for every program.',
                      '**What the 94 say.** 6 of them begin with a run: x 5 of these let the code stop for lack of room instead, 2 of them also at an arithmetic overflow. The other 3 ask for no run: given room enough, the x86 code comes to its answer, in 2 of them within a number of steps that the theorem states.',
                      'For 4 of the 5 there is a second theorem with neither the run nor the stop. 1 of the 94 say what stands in memory afterwards, at least in the buffers that the program writes; the other 8 say nothing of memory.',
                      '**1 jobs had a price and end in a listed theorem.** 0 ended inside their range, 1 over it, 0 under it. By the first price that was written it would be 1 inside, 0 over, 0 under.',
                      'In sum 2 to 5 builds were priced and 9 were made. They end in 65 of the 94 theorems. For the last step to the other 29 we found no range and no plain number, at most a ceiling. We know of 4 stages before such a last step that had a range of their own, and 4 of them ended inside it. '
                      'For 7 jobs it had replaced an earlier one (last column). For 8 jobs the price is a plain number and not a range: 6 took just so many builds, 2 took more.', t['PRICES'], 'the whole of `ares_create_query`: 2 to 5 builds were priced and 9 made', '## 2. b',
                      'The 4 result pages have 1,234 numbered rows, 1,200 hold, 5 are false, 4 hold in part, 3 are not scored, 2 are records, and 20 have no word of a verdict. **Read 1,200 as a ceiling:** 6 more table lines have such a word and no number of their own',
                      'All 10 rows that read as false or in part were read one by one. 1 of them are no missed predictions. **9 are:**', t['KINDS'],
                      '**7 of the 9 are about our own work** (`tool`, `record`, `cost`), 0 about how a proof or a planted mistake would go, and **2 about the program, its translation or its compiled size.**',
                      'The 2 of the kind `program`: x And 9 is a floor, as 1,200 is a ceiling.', '## 3. c', t['OVERFLOW'], 'The 13 theorems of this table are others than the 94 of section 1. None of the 13 begins with a run of our intermediate language or lets the code stop for lack of room.', 'cells up to 2^20, CVE-2016-5180', '## 4. d', '77'])
    arms = [('the page as the tools have it', page, 0, [(31, ['2^20'])]), ('a number typed wrong', page.replace('1,572', '1,527'), 1, None), ('a cell of a table changed', page.replace('| 9 | over |', '| 8 | over |'), 1, None),
            ('a row of a table gone', page.replace('\n| c |', ''), 1, None), ('a row added by hand', page.replace('\n| c |', '\n| c |\n| d |'), 1, None), ('one sum wrong', page.replace('All 10 rows', 'All 11 rows'), 1, None),
            ('one theorem more that begins with a run', page.replace('6 of them begin', '7 of them begin'), 1, None), ('the ceiling not the same number', page.replace('**Read 1,200', '**Read 1,201'), 1, None), ('a sentence broken over two lines is the same sentence', page.replace('There are 1,572', 'There are\n1,572'), 0, None),
            ('an empty page', '', len(PHRASES) + 6, None)]
    bad = 0
    for name, text, n, left in arms:
        got = check(text, o)
        ok = len(got[0]) == n and (left is None or [x[1] for x in got[1]] == [x[1] for x in left])
        bad += not ok
        print('%s %s: %d faults%s' % ('ok ' if ok else 'BAD', name, len(got[0]), '' if ok else ', want %d: %r' % (n, got)))
    for k, a, b in (('says', 'of them without a run 0', 'of them without a run 1'), ('says', 'among the listed 0', 'among the listed 1')):
        got = check(page, dict(o, **{k: o[k].replace(a, b)}))
        ok = len(got[0]) == 1
        bad += not ok
        print('%s the output `%s` says "%s": %d faults' % ('ok ' if ok else 'BAD', k, b, len(got[0])))
    for k in o:
        got = check(page, dict(o, **{k: ''}))
        ok = len(got[0]) > 0
        bad += not ok
        print('%s the output `%s` empty: %d faults' % ('ok ' if ok else 'BAD', k, len(got[0])))
    print('selftest: %d arms, %d bad' % (len(arms) + 2 + len(o), bad))
    return 1 if bad else 0


def main(a):
    if a == ['--selftest']:
        return selftest()
    if len(a) != 3 or a[0] != '--layer' or a[2] not in ('check', 'tables'):
        print(__doc__.split('\n\n')[1])
        return 64
    o = outputs(a[1])
    if a[2] == 'tables':
        print('\n\n'.join(tables(o).values()))
        return 0
    bad, left, held = check(open(os.path.join(ROOT, 'STUDY-SUMMARY.md'), encoding='utf-8').read(), o)
    for b in bad:
        print('FAULT ' + b)
    print('%d sentences and 3 tables held to the tools, %d faults' % (held, len(bad)))
    for i, ns in left:
        print('no tool prints, line %d: %s' % (i, ' '.join(ns)))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
