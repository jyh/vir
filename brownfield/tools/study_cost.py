#!/usr/bin/env python3
"""study_cost.py: what each listed theorem of this layer cost, in builds, and what had been priced (table 1 of the study's summary).

  python3 -I tools/study_cost.py --layer DIR charges    one row for each module that holds a listed theorem (TSV on stdout)
  python3 -I tools/study_cost.py --layer DIR prices     one row for each priced job of STUDY-PRICES.tsv (TSV on stdout)
  python3 -I tools/study_cost.py --layer DIR totals     the sums that the summary page quotes
  python3 -I tools/study_cost.py --selftest             a made layer, and one planted change for each rule below

DIR is this folder in a full checkout (it needs the Lean files, logs/ and, for `prices`, the git history).

THE RULES
 A build is one logs/bf-N.log. Its first line names its targets (a build) or its imports (an audit of a file). GREEN: its last
   `saltbuild EXIT=` is 0. RED: it is another number. NO VERDICT: there is no such line.
 A listed theorem is a row of the three HEADLINES lists, or of EXTRA below. Its module's FIRST GREEN is the first log, by number,
   with a line `Built <module>`, whatever the log's own end: Lean built the file then.
 EVERY BUILD IS CHARGED ONCE. The modules that hold listed theorems are put in the order of their first green (then by the size of
   their import closure). A library module belongs to the first of them that imports it, itself included. A build is charged to
   the LAST owner, in that order, among the modules that it names (targets, imports) or built (`Built <module>`). A build that
   names and built no module with an owner is charged to nothing. So charges + uncharged = all logs, a later theorem that uses an
   earlier one's files is not charged for them, and a file that was only ever built together with a later one's has 0 builds.
 A PRICED JOB'S BUILDS are the logs that the job's own result pages name (STUDY-PRICES.tsv, beside tools/, columns `logs` and
   `pages`), and not the files that Lean built: a later job that imports the same file is another job. `prices` REFUSES a row
   whose words for the price are not on the page, a build that has no log, one that no page of the job names, one that started
   before the price page's first commit, one that is in two jobs, a theorem that is in no list or was first green in a build
   that is not the job's, and a total that differs from the one the job's page states. The numbers of the logs that the pages
   name between the job's first and last build and that the row leaves out are printed.
 EVERY LISTED THEOREM is in one row of STUDY-PRICES.tsv or in one row of STUDY-NOPRICE.tsv (for the last step to it, no range of
   builds and no plain number was found; the page and the words of a ceiling, where there is one). `prices` REFUSES a theorem that
   is in neither, or in two rows. A stage before that last step that had a price of its own stands in the same row (column
   `earlier`), held to its page, its logs and the pages that name them as a job is. It ends in no listed theorem and is in no sum.
 THE PRICE is the last one that was written before the job's first build. Where it replaced an earlier one (column `first`), the
   verdict against that one is printed too. A first price of two parts (`35-90+10-17`) is their sum.

WHAT IT DOES NOT SAY
 - A charge is by file, not by purpose: a red control and a failed proof are both RED, and a measuring probe counts as a build.
 - The first theorem of a kind pays for the tools that the later ones use. That is the rule's choice, not a fact about difficulty.
 - Builds are not hours. A build that Lean ran by itself in an editor, or outside the logs, is not here.
 - A price page is a page for a job, and a job is not always one theorem: `prices` lists jobs.
 - `prices` counts what the pages name. A build that a job made and no page of it names is not counted (the whole of
   ares_create_query has 7 such probes: bf-719 to 721, 747, 759, 870, 871).
 - That STUDY-NOPRICE.tsv is right to say "no price" is one reader's search, and its earlier stages are those that were found; the
   tool checks only that no theorem is forgotten.
 - A file is read for its numbers: a page that names a log of another job
   does not make it this job's, and which of them are is the choice of the reader who wrote the row.
"""
import collections, datetime, glob, io, os, re, subprocess, sys, tempfile

LISTS = ('HEADLINES-BROWNFIELD-X86.tsv', 'HEADLINES-BROWNFIELD-X86-HARDENED.tsv', 'HEADLINES-BROWNFIELD-STEPS.tsv')
EXTRA = [('in no list', 'cjson_minify_x86_out_reaches', 'Brownfield.S2B.TotalCj')]
# the listed theorems that are about no program of the study, by the first letters of the name
GROUPS = [('the compiler itself, for every program', ('compile_x86',)), ('two probes of a few lines, u32_add and land', ('u32_add_', 'land_'))]
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+(.+?)\s*$')
BUILT = re.compile(rb'^\S+ \[\d+/\d+\] Built ([\w.\']+)', re.M)
EXIT = re.compile(rb'^saltbuild EXIT=(\d+)', re.M)
ONE = re.compile(r'bf-(\d+)(?![0-9A-Za-z_])')
RANGE = re.compile(r'bf-(\d+) ?(?:\.\.|…|–| to | through ) ?(?:bf-)?(\d+)')
LIST = re.compile(r'bf-(\d+)((?:(?:, and |, | and )\d{3,4}(?![0-9A-Za-z_]))+)')
HERE = os.path.dirname(os.path.abspath(__file__))


class Layer:
    def __init__(self, root, extra=EXTRA):
        self.root = root
        self.mods = {}
        for d, ds, fs in os.walk(root):
            ds[:] = [x for x in ds if x not in ('.lake', 'logs', '__pycache__')]
            for f in fs:
                if f.endswith('.lean'):
                    p = os.path.join(d, f)
                    imps = []
                    with open(p, encoding='utf-8', errors='replace') as h:
                        for i, line in enumerate(h):
                            g = IMPORT.match(line)
                            if g:
                                imps += g.group(1).split()
                            elif i > 400:
                                break
                    self.mods[os.path.relpath(p, root)[:-5].replace(os.sep, '.')] = imps
        self.theorems = []
        for f in LISTS:
            p = os.path.join(root, f)
            for line in open(p, encoding='utf-8'):
                c = line.rstrip('\n').split('\t')
                if c[0] == 'brownfield':
                    path = c[2].rsplit(':', 1)[0]
                    self.theorems.append((f[len('HEADLINES-BROWNFIELD-'):-4], c[1], path[len('brownfield/'):-5].replace('/', '.')))
        self.theorems += extra
        gone = [t for t in self.theorems if t[2] not in self.mods]
        if gone:
            raise SystemExit('REFUSED: a listed theorem names a file that is not here: %s' % gone)
        self.logs = {}
        self.first = {}
        for p in glob.glob(os.path.join(root, 'logs', 'bf-*.log')):
            g = re.fullmatch(r'bf-(\d+)\.log', os.path.basename(p))
            if not g:
                continue
            n = int(g.group(1))
            raw = open(p, 'rb').read()
            head = raw.split(b'\n', 1)[0].decode('utf-8', 'replace')
            kv = dict(re.findall(r'(\w+)=(\S+)', head))
            ex = EXIT.findall(raw)
            tg = [t for t in (kv.get('targets', '') + ',' + kv.get('imports', '')).split(',') if t and t != '-']
            built = {x.decode() for x in BUILT.findall(raw)}
            self.logs[n] = (kv.get('mode', '?'), tg + sorted(built), int(kv.get('start', 0)), None if not ex else int(ex[-1]))
            for m in built:
                if n < self.first.get(m, 1 << 60):
                    self.first[m] = n
        self.memo = {}
        self.charge()

    def closure(self, m):
        if m not in self.memo:
            seen, st = set(), [m]
            while st:
                x = st.pop()
                if x in self.mods and x not in seen:
                    seen.add(x)
                    st += self.mods[x]
            self.memo[m] = seen
        return self.memo[m]

    def charge(self):
        units = sorted({t[2] for t in self.theorems}, key=lambda m: (self.first.get(m, 1 << 60), len(self.closure(m)), m))
        self.order = units
        rank = {m: i for i, m in enumerate(units)}
        self.owner = {}
        for m in units:
            for x in self.closure(m):
                self.owner.setdefault(x, m)
        self.charged = collections.defaultdict(list)
        self.uncharged = []
        for n in sorted(self.logs):
            ow = [self.owner[t] for t in self.logs[n][1] if t in self.owner]
            if ow:
                self.charged[max(ow, key=rank.get)].append(n)
            else:
                self.uncharged.append(n)

    def split(self, ns):
        g = sum(1 for n in ns if self.logs[n][3] == 0)
        z = sum(1 for n in ns if self.logs[n][3] is None)
        return g, len(ns) - g - z, z

    def day(self, n):
        return datetime.datetime.fromtimestamp(self.logs[n][2] / 1000).strftime('%Y-%m-%d')


def charges(L, out):
    out.write('# made by tools/study_cost.py charges; the rules are in its header; rows in the order of the first green build\n')
    out.write('module\ttheorems\tlists\tfirst_green\tday\tbuilds\tgreen\tred\tno_verdict\tfirst_charged\n')
    by = collections.OrderedDict((m, []) for m in L.order)
    for lst, name, m in L.theorems:
        by[m].append((lst, name))
    for m, ts in by.items():
        ns = L.charged[m]
        g, r, z = L.split(ns)
        f = L.first.get(m)
        out.write('\t'.join([m, ','.join(t[1] for t in ts), ','.join(sorted({t[0] for t in ts})), 'bf-%d' % f if f else 'NONE',
                             L.day(f) if f else '-', str(len(ns)), str(g), str(r), str(z), 'bf-%d' % ns[0] if ns else '-']) + '\n')


def totals(L, out):
    ns = [n for m in L.order for n in L.charged[m]]
    g, r, z = L.split(ns)
    ug, ur, uz = L.split(L.uncharged)
    out.write('theorems %d in %d modules, %d without a first green\n' % (len(L.theorems), len(L.order), sum(1 for m in L.order if m not in L.first)))
    out.write('logs %d = charged %d (green %d, red %d, no verdict %d) + uncharged %d (green %d, red %d, no verdict %d)\n' % (
        len(L.logs), len(ns), g, r, z, len(L.uncharged), ug, ur, uz))
    sizes = sorted((len(L.charged[m]) for m in L.order))
    out.write('builds for a module: median %d, largest %d, with 3 or fewer %d of %d\n' % (sizes[len(sizes) // 2], sizes[-1], sum(1 for s in sizes if s <= 3), len(sizes)))
    out.write('modules with no build of their own: %d (%s)\n' % (sizes.count(0), ', '.join(m for m in L.order if not L.charged[m]) or '-'))
    rest = list(L.theorems)
    for what, starts in GROUPS:
        out.write('theorems about %s: %d\n' % (what, sum(t[1].startswith(starts) for t in rest)))
        rest = [t for t in rest if not t[1].startswith(starts)]
    sizes = sorted(len(L.charged[m]) for m in {t[2] for t in rest})
    if sizes:
        out.write('theorems about the programs of the study: %d in %d modules; builds for a module: median %d, largest %d, with 3 or fewer %d of %d\n' % (
            len(rest), len(sizes), sizes[len(sizes) // 2], sizes[-1], sum(1 for s in sizes if s <= 3), len(sizes)))
    if len(ns) + len(L.uncharged) != len(L.logs):
        raise SystemExit('REFUSED: charges and uncharged do not add up')


def first_commit_ms(root, page):
    r = subprocess.run(['git', '-C', root, 'log', '--diff-filter=A', '--follow', '--format=%at', '--', page], capture_output=True, text=True)
    ts = r.stdout.split()
    if r.returncode or not ts:
        raise SystemExit('REFUSED: no first commit for %s' % page)
    return int(ts[-1]) * 1000


def named(text):
    """the numbers of the logs that a text names: `bf-N`; a range of at most 60 (`bf-A..B`, `bf-A to bf-B`, `bf-A–B`), as tools/chain_logs.py
    reads them; and a list `bf-A, B and C` whose numbers have three or four digits and lie within 60 of A"""
    ns = {int(n) for n in ONE.findall(text)}
    for a, b in RANGE.findall(text):
        if int(a) < int(b) <= int(a) + 60:
            ns |= set(range(int(a), int(b) + 1))
    for a, rest in LIST.findall(text):
        ns |= {int(b) for b in re.findall(r'\d+', rest) if abs(int(b) - int(a)) <= 60}
    return ns


def runs(ns):
    out, ns = [], sorted(ns)
    for n in ns:
        if out and out[-1][1] == n - 1:
            out[-1][1] = n
        else:
            out.append([n, n])
    return ', '.join('bf-%d' % a if a == b else 'bf-%d to %d' % (a, b) for a, b in out)


def side(n, lo, hi):
    return 'under' if n < lo else 'over' if n > hi else 'inside'


def prices(L, out, table=None, when=first_commit_ms):
    what = 'STUDY-PRICES.tsv'
    table = table or os.path.join(os.path.dirname(HERE), what)
    def text(page):
        try:
            return ' '.join(open(os.path.join(L.root, page), encoding='utf-8').read().split())
        except FileNotFoundError:
            no('there is no page %s' % page)

    def no(why):
        raise SystemExit('REFUSED: %s line %d: %s' % (what, i, why))

    def said(page, words):
        if ' '.join(words.split()) not in text(page):
            no('the quoted words are not on %s' % page)

    def builds(who, page, logs, pages):
        """the builds of a job or a stage. Each has a log, started after the price's page was first written, is in no other row, and is named by one of the pages"""
        ns = set()
        for part in logs.split(','):
            a, _, b = part.partition('-')
            ns |= set(range(int(a), int(b or a) + 1))
        gone = sorted(n for n in ns if n not in L.logs)
        if gone:
            no('no log for %s' % runs(gone))
        written = when(L.root, page)
        early = [n for n in ns if L.logs[n][2] <= written]
        if early:
            no('%s started before the price was written' % runs(early))
        twice = [n for n in ns if n in taken]
        if twice:
            no('%s is in the job "%s" too' % (runs(twice), taken[min(twice)]))
        taken.update((n, who) for n in ns)
        cited = set()
        for g in pages.split():
            fs = [os.path.basename(p) for p in glob.glob(os.path.join(L.root, g))]
            if not fs:
                no('no page %s' % g)
            for f in fs:
                cited |= named(open(os.path.join(L.root, f), encoding='utf-8').read())
        if ns - cited:
            no('no page of the job names %s' % runs(ns - cited))
        return ns, cited
    out.write('# made by tools/study_cost.py prices from STUDY-PRICES.tsv; the rules are in its header\n')
    out.write('job\tpage\tpriced\tbuilds\tgreen\tred\tverdict\tfirst_price\tagainst_it\n')
    names = {t[1]: t[2] for t in L.theorems}
    tally, first_tally, taken, over, plain, low_sum, high_sum = collections.Counter(), collections.Counter(), {}, [], [], 0, 0
    placed, replaced = {}, 0
    for i, line in enumerate(open(table, encoding='utf-8'), 1):
        if line.startswith('#') or not line.strip() or line.startswith('job\t'):
            continue
        c = line.rstrip('\n').split('\t')
        if len(c) != 10:
            no('%d cells, not 10' % len(c))
        job, page, low, high, quote, first, theorems, logs, pages, total = c
        lo, hi = int(low), int(high)
        said(page, quote)
        if not {str(lo), str(hi)} <= set(re.findall(r'\d+', quote)):
            no('the quoted words do not state %d and %d' % (lo, hi))
        ns, cited = builds(job, page, logs, pages)
        for t in theorems.split(','):
            if t not in names:
                no('%s is in no list' % t)
            if t in placed:
                no('%s ends the job "%s" too' % (t, placed[t]))
            placed[t] = job
            if L.first.get(names[t]) not in ns:
                no('%s was first green in bf-%s, which is not the job\'s' % (t, L.first.get(names[t])))
        if total != '-':
            n, p, words = total.split(' :: ')
            said(p, words)
            if n not in re.findall(r'\d+', words):
                no('the quoted words do not state %s' % n)
            if int(n) != len(ns):
                no('%s states %s builds and the row has %d' % (p, n, len(ns)))
        v = w = side(len(ns), lo, hi)
        fp = '-'
        if first != '-':
            r, p, words = first.split(' :: ')
            said(p, words)
            ends = [x.split('-') for x in r.split('+')]
            if any(n not in re.findall(r'\d+', words) for x in ends for n in x):
                no('the quoted words do not state %s' % r)
            a, b = (sum(int(x[k]) for x in ends) for k in (0, 1))
            fp, w = '%d to %d' % (a, b) if a != b else str(a), side(len(ns), a, b)
            replaced += 1
        tally[v] += 1
        plain += [v] if lo == hi else []
        first_tally[w] += 1
        low_sum, high_sum = low_sum + lo, high_sum + hi
        g, r, z = L.split(ns)
        out.write('\t'.join([job, page, '%d to %d' % (lo, hi) if lo != hi else str(lo), str(len(ns)), str(g), str(r), v, fp, w if fp != '-' else '-']) + '\n')
        rest = {n for n in cited if min(ns) < n < max(ns)} - ns
        if rest:
            over.append('# %s: named on its pages and not counted: %s\n' % (job, runs(rest)))
    jobs_end, made, what, stages = len(placed), len(taken), 'STUDY-NOPRICE.tsv', []
    for i, line in enumerate(open(os.path.join(os.path.dirname(table), what), encoding='utf-8'), 1):
        if line.startswith('#') or not line.strip() or line.startswith('theorems\t'):
            continue
        c = line.rstrip('\n').split('\t')
        if len(c) != 4:
            no('%d cells, not 4' % len(c))
        if (c[1] == '-') != (c[2] == '-'):
            no('a page without its words, or words without their page')
        if c[1] != '-':
            said(c[1], c[2])
        for e in c[3].split(' ;; ') if c[3] != '-' else []:
            r, page, words, logs, pages = e.split(' :: ')
            lo, hi = map(int, r.split('-'))
            said(page, words)
            if not {str(lo), str(hi)} <= set(re.findall(r'\d+', words)):
                no('the quoted words do not state %s' % r)
            n = len(builds('a stage before ' + c[0], page, logs, pages)[0])
            stages.append((c[0], page, lo, hi, n, side(n, lo, hi)))
        for t in c[0].split(','):
            if t not in names:
                no('%s is in no list' % t)
            if t in placed:
                no('%s has a place already (%s)' % (t, placed[t]))
            placed[t] = 'no price'
    lost = sorted(set(names) - set(placed))
    if lost:
        raise SystemExit('REFUSED: in neither STUDY-PRICES.tsv nor STUDY-NOPRICE.tsv: %s' % ', '.join(lost))
    out.write('# theorems: %d end a priced job, %d have no price for their last step\n' % (jobs_end, len(placed) - jobs_end))
    out.write('# jobs %d, priced %d to %d builds in sum, made %d\n' % (sum(tally.values()), low_sum, high_sum, made))
    out.write('# by the price: inside %d, over %d, under %d\n' % (tally['inside'], tally['over'], tally['under']))
    out.write('# by the first price written: inside %d, over %d, under %d\n' % (first_tally['inside'], first_tally['over'], first_tally['under']))
    out.write('# jobs whose price had replaced an earlier one: %d\n' % replaced)
    out.write('# jobs with a plain number for a price: %d, that took just so many %d, more %d, fewer %d\n' % (len(plain), plain.count('inside'), plain.count('over'), plain.count('under')))
    ends = [s[5] for s in stages]
    out.write('# stages before an unpriced last step that had a price of their own: %d, inside %d, over %d, under %d\n' % (len(ends), ends.count('inside'), ends.count('over'), ends.count('under')))
    for s in stages:
        out.write('#   before %s: %s, %d to %d, made %d, %s\n' % s)
    out.write(''.join(over))


def selftest():
    row = 'B\tPRICE-B.md\t2\t3\tThe price: 2 to 3 builds.\t4-5 :: PRICE-A.md :: 4 to 5\ttb\t3-5\tRESULTS-B*.md\t3 :: RESULTS-B.md :: 3 in all\n'

    def made(d, change=None):
        files = {
            'Brownfield/Base.lean': 'import Mathlib\n', 'Brownfield/A.lean': 'import Brownfield.Base\n',
            'Brownfield/B.lean': 'import Brownfield.Base\nimport Brownfield.BB\n', 'Brownfield/BB.lean': '', 'Brownfield/Other.lean': '',
            LISTS[0]: 'layer\tname\tdecl\nbrownfield\tta\tbrownfield/Brownfield/A.lean:3\n',
            LISTS[1]: 'brownfield\ttb\tbrownfield/Brownfield/B.lean:9\n', LISTS[2]: '',
            'PRICE-A.md': 'at first 4 to 5\n', 'PRICE-B.md': 'The price:\n2 to 3 builds.\n',
            'RESULTS-B.md': 'bf-003 to bf-004, 3 in all\n', 'RESULTS-B2.md': 'then bf-005\n',
            'STUDY-PRICES.tsv': 'job\tpage\n' + row,
            'STUDY-NOPRICE.tsv': 'theorems\tpage\twords\tearlier\nta\tPRICE-A.md\tat first 4\t-\n',
            'logs/bf-001.log': 'x: mode=build targets=Brownfield.Base start=1000\nsaltbuild EXIT=1\n',
            'logs/bf-002.log': 'x: mode=build targets=Brownfield.A start=2000\n✔ [1/2] Built Brownfield.A (1s)\nsaltbuild EXIT=0\n',
            'logs/bf-003.log': 'x: mode=build targets=Brownfield.BB start=3000\nsaltbuild EXIT=1\n',
            'logs/bf-004.log': 'x: mode=audit file=q.lean imports=Brownfield.A,Brownfield.B start=4000\n✔ [1/2] Built Brownfield.B (1s)\nsaltbuild EXIT=0\n',
            'logs/bf-005.log': 'x: mode=build targets=Brownfield.B start=5000\n',
            'logs/bf-006.log': 'x: mode=build targets=Brownfield.Other start=6000\nsaltbuild EXIT=0\n',
        }
        files.update(change or {})
        for f, s in files.items():
            if s is None:
                continue
            os.makedirs(os.path.dirname(os.path.join(d, f)) or d, exist_ok=True)
            with open(os.path.join(d, f), 'w', encoding='utf-8') as h:
                h.write(s)

    def run(change=None, t0=2500):
        with tempfile.TemporaryDirectory() as d:
            made(d, change)
            try:
                L = Layer(d, extra=[])
                o = io.StringIO()
                prices(L, o, table=os.path.join(d, 'STUDY-PRICES.tsv'), when=lambda r, p: t0)
                got = o.getvalue().split('\n')
                cells = [x for x in got if x.startswith('B\t')][0].split('\t')
                return ({m.split('.')[-1]: L.charged[m] for m in L.order}, L.uncharged, L.split(L.charged['Brownfield.B']), cells[3:7] + cells[8:],
                        [x for x in got if 'not counted' in x], [x for x in got if x.startswith('#   before')])
            except SystemExit as e:
                return str(e)

    def table(*pairs):
        r = row
        for a, b in pairs:
            assert r.count(a) == 1, a
            r = r.replace(a, b)
        return {'STUDY-PRICES.tsv': r}

    def stage(r, logs):
        return {'STUDY-NOPRICE.tsv': 'ta\tPRICE-A.md\tat first 4\t%s :: PRICE-A.md :: at first 4 to 5 :: %s :: RESULTS-A.md\n' % (r, logs), 'RESULTS-A.md': 'bf-002, bf-005 and bf-006\n'}
    A, U, S3, P = {'A': [1, 2], 'B': [3, 4, 5]}, [6], (1, 1, 1), ['3', '1', '1', 'inside', 'under']
    green = 'x: mode=build targets=Brownfield.B start=2000\n✔ [1/2] Built Brownfield.B (1s)\nsaltbuild EXIT=0\n'
    arms = [
        ('the made layer', None, 2500, (A, U, S3, P, [])),
        ('B is built before A: the shared file is B\'s, and the row is refused', {'logs/bf-002.log': green}, 2500, 'tb was first green in bf-2'),
        ('a file that no listed theorem imports goes uncharged', {'Brownfield/B.lean': 'import Brownfield.Base\n'}, 2500, ({'A': [1, 2], 'B': [4, 5]}, [3, 6], (1, 0, 1), P, [])),
        ('a file with an owner, built by a build that names none', {'logs/bf-006.log': 'x: mode=build targets=Brownfield.Other start=6000\n✔ [1/2] Built Brownfield.BB (1s)\nsaltbuild EXIT=0\n'}, 2500,
         ({'A': [1, 2], 'B': [3, 4, 5, 6]}, [], (2, 1, 1), P, [])),
        ('an EXIT that is not 0 is red', {'logs/bf-004.log': 'x: mode=audit imports=Brownfield.B start=4000\n✔ [1/2] Built Brownfield.B (1s)\nsaltbuild EXIT=134\n'}, 2500, (A, U, (0, 2, 1), ['3', '0', '2', 'inside', 'under'], [])),
        ('a price that is too low', dict(table(('\t2\t3\tThe price: 2 to 3', '\t1\t2\tThe price: 1 to 2')), **{'PRICE-B.md': 'The price: 1 to 2 builds.'}), 2500, (A, U, S3, ['3', '1', '1', 'over', 'under'], [])),
        ('a price that is too high', dict(table(('\t2\t3\tThe price: 2 to 3', '\t4\t6\tThe price: 4 to 6')), **{'PRICE-B.md': 'The price: 4 to 6 builds.'}), 2500, (A, U, S3, ['3', '1', '1', 'under', 'under'], [])),
        ('a log that the pages name and the row leaves out is printed', dict(table(('3-5', '3-4,6')), **{'RESULTS-B.md': 'bf-003 to bf-004, 3 in all, bf-006\n'}), 2500, None),
        ('a page that names a build in a list', {'RESULTS-B.md': '3 in all: bf-004, 003, 100 and 9999 lines\n'}, 2500, (A, U, S3, P, [])),
        ('no first price', table(('4-5 :: PRICE-A.md :: 4 to 5', '-')), 2500, (A, U, S3, ['3', '1', '1', 'inside', '-'], [])),
        ('a build that started before the price', None, 3500, 'bf-3 started before'),
        ('a build that no page names', {'RESULTS-B2.md': 'nothing\n'}, 2500, 'no page of the job names bf-5'),
        ('a build without a log', table(('3-5', '3-5,7')), 2500, 'no log for bf-7'),
        ('a build in two jobs', {'STUDY-PRICES.tsv': row + row.replace('B\t', 'C\t', 1)}, 2500, 'bf-3 to 5 is in the job "B" too'),
        ('a total that is not the row\'s', table(('\t3-5\t', '\t3-4\t')), 2500, 'RESULTS-B.md states 3 builds and the row has 2'),
        ('a total whose words do not state it', table(('3 :: RESULTS-B.md :: 3 in all', '3 :: RESULTS-B.md :: in all')), 2500, 'the quoted words do not state 3'),
        ('a price whose words do not state it', table(('\t2\t3\t', '\t2\t4\t')), 2500, 'the quoted words do not state 2 and 4'),
        ('a price that is only a part of a number in its words', dict(table(('\t2\t3\tThe price: 2 to 3', '\t2\t3\tThe price: 20 to 30')), **{'PRICE-B.md': 'The price: 20 to 30 builds.'}), 2500,
         'the quoted words do not state 2 and 3'),
        ('a quote that is not on the page', {'PRICE-B.md': 'The price: 2 to 4 builds.\n'}, 2500, 'the quoted words are not on PRICE-B.md'),
        ('a first price that is not on its page', {'PRICE-A.md': 'nothing\n'}, 2500, 'the quoted words are not on PRICE-A.md'),
        ('a page of the job that is gone', table(('RESULTS-B*.md', 'RESULTS-B*.md RESULTS-C.md')), 2500, 'no page RESULTS-C.md'),
        ('a theorem in no list', table(('\ttb\t', '\ttc\t')), 2500, 'tc is in no list'),
        ('a theorem in neither file', {'STUDY-NOPRICE.tsv': 'theorems\tpage\twords\tearlier\n'}, 2500, 'in neither STUDY-PRICES.tsv nor STUDY-NOPRICE.tsv: ta'),
        ('a theorem in both files', {'STUDY-NOPRICE.tsv': 'ta,tb\t-\t-\t-\n'}, 2500, 'STUDY-NOPRICE.tsv line 1: tb has a place already (B)'),
        ('a theorem that ends two jobs', table(('\ttb\t', '\ttb,tb\t')), 2500, 'tb ends the job "B" too'),
        ('a ceiling whose words are not on its page', {'STUDY-NOPRICE.tsv': 'ta\tPRICE-A.md\tat most 4\t-\n'}, 2500, 'STUDY-NOPRICE.tsv line 1: the quoted words are not on PRICE-A.md'),
        ('a ceiling without its page', {'STUDY-NOPRICE.tsv': 'ta\t-\tat first 4\t-\n'}, 2500, 'words without their page'),
        ('an earlier stage, under its price', stage('4-5', '6'), 2500, ['#   before ta: PRICE-A.md, 4 to 5, made 1, under']),
        ('an earlier stage with a build of a job', stage('4-5', '5-6'), 2500, 'bf-5 is in the job "B" too'),
        ('an earlier stage whose words do not state its price', stage('3-5', '6'), 2500, 'STUDY-NOPRICE.tsv line 1: the quoted words do not state 3-5'),
        ('an earlier stage whose build no page names', dict(stage('4-5', '6'), **{'RESULTS-A.md': 'bf-005\n'}), 2500, 'no page of the job names bf-6'),
        ('an earlier stage that started before its price', stage('4-5', '2'), 2500, 'bf-2 started before the price was written'),
        ('a first price that is a sum', dict(table(('4-5 :: PRICE-A.md :: 4 to 5', '1-2+1-3 :: PRICE-A.md :: 1 to 2 and 1 to 3')), **{'PRICE-A.md': 'at first 4, 1 to 2 and 1 to 3\n'}), 2500, (A, U, S3, ['3', '1', '1', 'inside', 'inside'], [])),
        ('a sum that its words do not state', table(('4-5 :: PRICE-A.md', '4-5+1-2 :: PRICE-A.md')), 2500, 'the quoted words do not state 4-5+1-2'),
        ('a listed file that is gone', {LISTS[1]: 'brownfield\ttb\tbrownfield/Brownfield/C.lean:9\n'}, 2500, 'a listed theorem names a file'),
    ]
    bad = 0
    for name, ch, t0, want in arms:
        got = run(ch, t0)
        if want is None:
            ok = not isinstance(got, str) and got[4] == ['# B: named on its pages and not counted: bf-5']
        elif isinstance(want, str):
            ok = isinstance(got, str) and got.startswith('REFUSED') and want in got
        elif isinstance(want, list):
            ok = not isinstance(got, str) and got[5] == want
        else:
            ok = got[:5] == want and got[5] == []
        print('%s  %s%s' % ('ok ' if ok else 'BAD', name, '' if ok else '  got %r' % (got,)))
        bad += not ok
    print('selftest: %d arms, %d bad' % (len(arms), bad))
    return 1 if bad else 0


def main(a):
    if a == ['--selftest']:
        return selftest()
    if len(a) != 3 or a[0] != '--layer' or a[2] not in ('charges', 'prices', 'totals'):
        print(__doc__.split('\n\n')[1])
        return 64
    {'charges': charges, 'prices': prices, 'totals': totals}[a[2]](Layer(a[1]), sys.stdout)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
