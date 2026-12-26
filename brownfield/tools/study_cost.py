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
   the LAST owner, in that order, among its targets. A build none of whose targets has an owner is charged to nothing.
   So charges + uncharged = all logs, and a later theorem that uses an earlier one's files is not charged for them.
 A priced job's SPENT is the number of builds charged to the job's theorems (or, for a job that names modules by pattern, the
   builds with a target of that pattern; a job may name both) that started after the price page was first committed: up to the
   first green of the last of them (`to_green`), and up to 24 hours after that (`spent`), since the prices count the red controls
   and those follow the green. The verdict compares `spent` with the range. An audit made weeks later is not the job's.

WHAT IT DOES NOT SAY
 - A charge is by file, not by purpose: a red control and a failed proof are both RED, and a measuring probe counts as a build.
 - The first theorem of a kind pays for the tools that the later ones use. That is the rule's choice, not a fact about difficulty.
 - Builds are not hours. A build that Lean ran by itself in an editor, or outside the logs, is not here.
 - A price page is a page for a job, and a job is not always one theorem: `prices` lists jobs.
"""
import collections, contextlib, datetime, fnmatch, glob, io, os, re, subprocess, sys, tempfile

LISTS = ('HEADLINES-BROWNFIELD-X86.tsv', 'HEADLINES-BROWNFIELD-X86-HARDENED.tsv', 'HEADLINES-BROWNFIELD-STEPS.tsv')
EXTRA = [('in no list', 'cjson_minify_x86_out_reaches', 'Brownfield.S2B.TotalCj')]
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+(.+?)\s*$')
BUILT = re.compile(rb'^\S+ \[\d+/\d+\] Built ([\w.\']+)', re.M)
DAY = 24 * 3600 * 1000
EXIT = re.compile(rb'^saltbuild EXIT=(\d+)', re.M)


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
            self.logs[n] = (kv.get('mode', '?'), tg, int(kv.get('start', 0)), None if not ex else int(ex[-1]))
            for m in {x.decode() for x in BUILT.findall(raw)}:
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
    if len(ns) + len(L.uncharged) != len(L.logs):
        raise SystemExit('REFUSED: charges and uncharged do not add up')


def first_commit_ms(root, page):
    r = subprocess.run(['git', '-C', root, 'log', '--diff-filter=A', '--follow', '--format=%at', '--', page], capture_output=True, text=True)
    ts = r.stdout.split()
    if r.returncode or not ts:
        raise SystemExit('REFUSED: no first commit for %s' % page)
    return int(ts[-1]) * 1000


def prices(L, out, when=first_commit_ms):
    out.write('# made by tools/study_cost.py prices from STUDY-PRICES.tsv; the rules are in its header\n')
    out.write('job\tpage\tpriced\tto_green\tspent\tverdict\n')
    tally = collections.Counter()
    names = {t[1]: t[2] for t in L.theorems}
    for i, line in enumerate(open(os.path.join(L.root, 'STUDY-PRICES.tsv'), encoding='utf-8'), 1):
        if line.startswith('#') or not line.strip() or line.startswith('job\t'):
            continue
        c = line.rstrip('\n').split('\t')
        if len(c) != 6:
            raise SystemExit('REFUSED: STUDY-PRICES.tsv line %d has %d cells, not 6' % (i, len(c)))
        job, page, low, high, what, quote = c
        text = ' '.join(open(os.path.join(L.root, page), encoding='utf-8').read().split())
        if ' '.join(quote.split()) not in text:
            raise SystemExit('REFUSED: STUDY-PRICES.tsv line %d: the quoted words are not on %s' % (i, page))
        t0 = when(L.root, page)
        ns, last = set(), []
        for w in what.split(','):
            if w in names:
                ns |= set(L.charged[names[w]])
                last.append(L.first.get(names[w]))
            else:
                hit = [m for m in L.mods if fnmatch.fnmatchcase(m, w)]
                if not hit:
                    raise SystemExit('REFUSED: STUDY-PRICES.tsv line %d: %s is no listed theorem and no module' % (i, w))
                ns |= {n for n in L.logs if any(t in hit for t in L.logs[n][1])}
                last.append(max((L.first[m] for m in hit if m in L.first), default=None))
        end = None if None in last else max(last)
        ns = sorted(n for n in ns if L.logs[n][2] > t0 and (end is None or L.logs[n][2] <= L.logs[end][2] + DAY))
        green = len([n for n in ns if end is not None and n <= end])
        lo, hi = int(low), int(high)
        v = 'no green' if end is None else 'stood before the price' if L.logs[end][2] <= t0 else 'under' if len(ns) < lo else 'over' if len(ns) > hi else 'inside'
        tally[v] += 1
        out.write('\t'.join([job, page, '%d to %d' % (lo, hi) if lo != hi else str(lo), str(green), str(len(ns)), v]) + '\n')
    out.write('# ' + ', '.join('%s %d' % kv for kv in sorted(tally.items())) + '\n')


def selftest():
    def made(d, change=None):
        files = {
            'Brownfield/Base.lean': 'import Mathlib\n', 'Brownfield/A.lean': 'import Brownfield.Base\n',
            'Brownfield/B.lean': 'import Brownfield.Base\nimport Brownfield.BB\n', 'Brownfield/BB.lean': '', 'Brownfield/Other.lean': '',
            LISTS[0]: 'layer\tname\tdecl\nbrownfield\tta\tbrownfield/Brownfield/A.lean:3\n',
            LISTS[1]: 'brownfield\ttb\tbrownfield/Brownfield/B.lean:9\n', LISTS[2]: '',
            'PRICE-B.md': 'The price:\n2 to 3 builds.\n',
            'STUDY-PRICES.tsv': 'job\tpage\tlow\thigh\twhat\tquote\nB\tPRICE-B.md\t2\t3\ttb\tThe price: 2 to 3 builds.\n',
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
                prices(L, o, when=lambda r, p: t0)
                row = [x for x in o.getvalue().split('\n') if x.startswith('B\t')][0].split('\t')
                return ({m.split('.')[-1]: L.charged[m] for m in L.order}, L.uncharged, L.split(L.charged['Brownfield.B']), row[3:6])
            except SystemExit as e:
                return str(e)[:60]
    base = ({'A': [1, 2], 'B': [3, 4, 5]}, [6], (1, 1, 1), ['2', '3', 'inside'])
    arms = [
        ('the made layer', None, 2500, base),
        ('B is built before A: the shared file is B\'s', {'logs/bf-002.log': 'x: mode=build targets=Brownfield.B start=2000\n✔ [1/2] Built Brownfield.B (1s)\nsaltbuild EXIT=0\n'}, 2500, None),
        ('a file that no listed theorem imports goes uncharged', {'Brownfield/B.lean': 'import Brownfield.Base\n'}, 2500, None),
        ('an EXIT that is not 0 is red', {'logs/bf-004.log': 'x: mode=audit imports=Brownfield.B start=4000\n✔ [1/2] Built Brownfield.B (1s)\nsaltbuild EXIT=134\n'}, 2500, None),
        ('a price written after the green', None, 4500, None),
        ('a price that is too low', {'STUDY-PRICES.tsv': '#\nB\tPRICE-B.md\t1\t1\ttb\tThe price: 2 to 3 builds.\n'}, 2500, None),
        ('a price that is too high', {'STUDY-PRICES.tsv': '#\nB\tPRICE-B.md\t4\t5\ttb\tThe price: 2 to 3 builds.\n'}, 2500, None),
        ('a build more than a day after the green is not the job\'s', {'logs/bf-005.log': 'x: mode=build targets=Brownfield.B start=%d\n' % (4001 + DAY)}, 2500, None),
        ('a job that names a file by its pattern too', {'STUDY-PRICES.tsv': 'B\tPRICE-B.md\t2\t3\ttb,Brownfield.Oth*\tThe price: 2 to 3 builds.\n', 'logs/bf-006.log': 'x: mode=build targets=Brownfield.Other start=6000\n✔ [1/2] Built Brownfield.Other (1s)\nsaltbuild EXIT=0\n'}, 2500, None),
        ('a quote that is not on the page', {'PRICE-B.md': 'The price: 2 to 4 builds.\n'}, 2500, 'REFUSED'),
        ('a listed file that is gone', {LISTS[1]: 'brownfield\ttb\tbrownfield/Brownfield/C.lean:9\n'}, 2500, 'REFUSED'),
    ]
    want = [
        base,
        ({'B': [1, 2, 3, 5], 'A': [4]}, [6], (1, 2, 1), None),
        ({'A': [1, 2], 'B': [4, 5]}, [3, 6], (1, 0, 1), ['1', '2', 'inside']),
        ({'A': [1, 2], 'B': [3, 4, 5]}, [6], (0, 2, 1), ['2', '3', 'inside']),
        (base[0], [6], (1, 1, 1), ['0', '1', 'stood before the price']),
        (base[0], [6], (1, 1, 1), ['2', '3', 'over']),
        (base[0], [6], (1, 1, 1), ['2', '3', 'under']),
        (base[0], [6], (1, 1, 1), ['2', '2', 'inside']),
        (base[0], [6], (1, 1, 1), ['4', '4', 'over']),
        'REFUSED', 'REFUSED']
    bad = 0
    for (name, ch, t0, _), w in zip(arms, want):
        got = run(ch, t0)
        if isinstance(w, str):
            ok = isinstance(got, str) and got.startswith(w)
        else:
            ok = not isinstance(got, str) and got[:3] == w[:3] and (w[3] is None or got[3] == w[3])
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
