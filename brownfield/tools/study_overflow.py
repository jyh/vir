#!/usr/bin/env python3
"""study_overflow.py: what an overflow writes, theorem by theorem (table 3 of the study's summary).

  python3 -I tools/study_overflow.py --layer DIR check     each row of STUDY-OVERFLOW.tsv against the tree; the table on stdout
  python3 -I tools/study_overflow.py --layer DIR hashes    theorem and hash of its statement, for the rows as they stand
  python3 -I tools/study_overflow.py --selftest

DIR is this folder in a full checkout (it needs the Lean files, the pages and logs/). The TSV is read from beside this tool's folder.

WHAT IS CHECKED, for each row
 - the module declares a theorem of that name, once, and the hash of its statement is the row's: the first 12 hex digits of the sha256
   of the text from `theorem` to the `:=` outside all brackets, runs of white space made one blank. A statement that is changed later
   turns the row red until somebody reads the sentence against it again.
 - the page names the theorem.
 - the newest log (by number) that prints the theorem's axioms is green, and they are propext, Classical.choice and Quot.sound at most.

WHAT IS NOT CHECKED
 - That the sentence in `says` is what the statement says. It was written by hand from the statement; the hash only holds the two together.
 - What the names inside the statement mean (`Called`, `runP`, `enc`, ...): a changed definition does not change the hash.
"""
import glob, hashlib, os, re, sys, tempfile

COLS = ['program', 'checks', 'calls', 'theorem', 'module', 'statement', 'page', 'says']
CHECKS, CALLS = ('off', 'on', 'both'), ('every', 'one', 'any program')
THREE = {'propext', 'Classical.choice', 'Quot.sound'}


def statement(text, name):
    """the statements of all theorems of this name in the text, white space made one blank"""
    out = []
    for m in re.finditer(r'^theorem ' + re.escape(name) + r'(?=[\s:({\[])', text, re.M):
        depth, i = 0, m.start()
        while i < len(text):
            c = text[i]
            depth += (c in '([{⟨') - (c in ')]}⟩')
            if depth == 0 and text.startswith(':=', i):
                break
            i += 1
        out.append(' '.join(text[m.start():i].split()))
    return out


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()[:12]


def slurp(p):
    with open(p, encoding='utf-8', errors='replace') as h:
        return h.read()


def logs(root):
    num = lambda p: int(re.search(r'bf-(\d+)\.log$', p).group(1))
    return [(num(p), slurp(p)) for p in sorted(glob.glob(os.path.join(root, 'logs', 'bf-*.log')), key=num, reverse=True) if re.search(r'bf-\d+\.log$', p)]


def rows(text):
    lines = [l for l in text.split('\n') if l and not l.startswith('#')]
    if not lines or lines[0].split('\t') != COLS:
        return ['the header is not ' + ' '.join(COLS)], []
    out, bad = [], []
    for l in lines[1:]:
        c = l.split('\t')
        if len(c) != len(COLS) or c[1] not in CHECKS or c[2] not in CALLS:
            bad.append('not %d cells, or an unknown word in `checks` or `calls`: %s' % (len(COLS), l[:80]))
        else:
            out.append(dict(zip(COLS, c)))
    if not out:
        bad.append('no rows')
    return bad, out


def check(root, text):
    bad, table = rows(text)
    old, seen = logs(root), set()
    for r in table:
        t = r['theorem']
        if t in seen:
            bad.append(t + ': two rows')
        seen.add(t)
        src = os.path.join(root, r['module'].replace('.', os.sep) + '.lean')
        st = statement(slurp(src), t) if os.path.exists(src) else []
        if len(st) != 1:
            bad.append('%s: %d declarations in %s' % (t, len(st), r['module']))
        elif digest(st[0]) != r['statement']:
            bad.append('%s: the statement has the hash %s and not %s' % (t, digest(st[0]), r['statement']))
        page = os.path.join(root, r['page'])
        if not os.path.exists(page) or not re.search(r'(?<![\w.])' + re.escape(t) + r'(?![\w])', slurp(page)):
            bad.append('%s: not named on %s' % (t, r['page']))
        ax = re.compile(r"'[\w.]*\." + re.escape(t) + r"' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))")
        r['log'] = ''
        for n, s in old:
            hit = ax.findall(s)
            if hit:
                names = {a for h in hit for a in re.split(r'[,\s]+', h[0]) if a}
                ends = re.findall(r'^saltbuild EXIT=(\d+)', s, re.M)
                if not ends or ends[-1] != '0':
                    bad.append('%s: the newest log with its axioms, bf-%d, is not green' % (t, n))
                if names - THREE:
                    bad.append('%s: bf-%d names the axioms %s' % (t, n, ' '.join(sorted(names - THREE))))
                r['log'] = 'bf-%d' % n
                break
        else:
            bad.append(t + ': no log prints its axioms')
    return bad, table


def selftest():
    lean = 'theorem a_run (h : x = (y := 1)) :\n    p ∧ q := by\n  simp\ntheorem a_run_more : True := trivial\n'
    log = "## x\ninfo: 'N.a_run' depends on axioms: [propext,\n Quot.sound]\nsaltbuild EXIT=0\n"
    want = digest('theorem a_run (h : x = (y := 1)) : p ∧ q')
    tsv = '# c\n' + '\t'.join(COLS) + '\n' + '\t'.join(['prog', 'off', 'every', 'a_run', 'M.A', want, 'RESULTS-A.md', 'it writes']) + '\n'
    arms = [('as it is', {}, tsv, 0),
            ('the statement changed', {'M/A.lean': lean.replace('p ∧ q', 'p ∨ q')}, tsv, 1),
            ('only the proof and the white space changed', {'M/A.lean': lean.replace('  simp', '  omega').replace(':\n    p', ': p')}, tsv, 0),
            ('the theorem is gone, one with a longer name stays', {'M/A.lean': lean.replace('theorem a_run (', 'theorem b_run (')}, tsv, 1),
            ('declared twice', {'M/A.lean': lean + lean}, tsv, 1),
            ('the page names only the longer name', {'RESULTS-A.md': 'see `a_run_more`\n'}, tsv, 1),
            ('a newer log with sorryAx', {'logs/bf-10.log': log.replace('propext,', 'sorryAx,')}, tsv, 1),
            ('an OLDER log with sorryAx', {'logs/bf-2.log': log.replace('propext,', 'sorryAx,')}, tsv, 0),
            ('the newest log is red', {'logs/bf-10.log': log.replace('EXIT=0', 'EXIT=1')}, tsv, 1),
            ('the newest log has no verdict', {'logs/bf-10.log': log.replace('saltbuild EXIT=0', '')}, tsv, 1),
            ('no log', {'logs/bf-9.log': 'saltbuild EXIT=0\n'}, tsv, 1),
            ('an unknown word', {}, tsv.replace('\toff\t', '\tno\t'), 2),
            ('two rows of one theorem', {}, tsv + tsv.split('\n')[2] + '\n', 1),
            ('an empty file', {}, '', 1)]
    bad = 0
    for name, change, text, n in arms:
        with tempfile.TemporaryDirectory() as d:
            files = {'M/A.lean': lean, 'RESULTS-A.md': 'it is `a_run`, and `a_run_more`\n', 'logs/bf-9.log': log}
            files.update(change)
            for f, s in files.items():
                p = os.path.join(d, *f.split('/'))
                os.makedirs(os.path.dirname(p), exist_ok=True)
                with open(p, 'w', encoding='utf-8') as h:
                    h.write(s)
            got = check(d, text)[0]
        ok = len(got) == n
        bad += not ok
        print('%s %s: %d faults%s' % ('ok ' if ok else 'BAD', name, len(got), '' if ok else ', want %d: %r' % (n, got)))
    print('selftest: %d arms, %d bad' % (len(arms), bad))
    return 1 if bad else 0


def main(a):
    if a == ['--selftest']:
        return selftest()
    if len(a) != 3 or a[0] != '--layer' or a[2] not in ('check', 'hashes'):
        print(__doc__.split('\n\n')[1])
        return 64
    text = slurp(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'STUDY-OVERFLOW.tsv'))
    if a[2] == 'hashes':
        for r in rows(text)[1]:
            print('%s\t%s' % (r['theorem'], ' '.join(digest(s) for s in statement(slurp(os.path.join(a[1], r['module'].replace('.', os.sep) + '.lean')), r['theorem']))))
        return 0
    bad, table = check(a[1], text)
    for b in bad:
        print('FAULT ' + b)
    if bad:
        print('no table: %d faults' % len(bad))
        return 1
    print('| program | checks | calls | what the theorem says of the cells | theorem | log |\n|---|---|---|---|---|---|')
    for r in table:
        print('| %s | %s | %s | %s | `%s` (%s) | %s |' % (r['program'], r['checks'], r['calls'], r['says'], r['theorem'], r['page'], r['log']))
    print('\n%d theorems; every: %d, one call: %d, any program: %d' % ((len(table),) + tuple(sum(r['calls'] == c for r in table) for c in CALLS)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
