#!/usr/bin/env python3
"""stamp_census.py: every time-of-day token in the tracked .md files at a rev, read at its EARLIEST instant and compared with
the commit that first carries it (row 950; the class of ERRATA-PREDICTIONS P-E1, ERRATA-DECLARATIONS D-E3, ERRATA-INPUTS I-E1).

A writing stamp cannot be later than the commit that adds it. The census reads every token, not only the stamps, so a token
that is a reference to a later event (a plan, a deadline) is also listed when it reads later; each flagged row is read by hand.

  stamp_census.py [--repo DIR] [--rev REV] [--known TSV] [--out TSV]
  stamp_census.py --selftest

Rules (PREDICTIONS-STAMPS-950 states them; this file is their only implementation):
- TOKEN: H:MM, HH:MM, HH:Mx or HH:MM:SS, hour < 24, minute < 60. Not preceded by a digit, letter, ':', '.', '-', '_', '/' or '+'
  (so `RESULTS-16:39` and `S2:13` are citations and `+0:38` a duration, not times; '+' added after the pin), except an ISO 'T' after a YYYY-MM-DD date; not followed by a digit.
- EARLIEST READING: HH:Mx is HH:M0:00, HH:MM is HH:MM:00. Zone: PST, PDT, UTC, Z or a +-HHMM offset written after the token
  (or after the end of a range that starts at it), else America/Los_Angeles, taking the earlier instant on the night the clocks
  fall back. Date: the nearest YYYY-MM-DD or MM-DD (month 10-12, year 2026) on the line within 40 characters before or 25 after
  the token; else the local date of the commit's author time.
- COMMIT, two axes: (1) `git blame --porcelain` at the rev, plain (no -M, no -C), which can only name a later commit; (2) the
  oldest commit of `git log --follow -S<context>` where the context is the token with up to 12 characters each side. The bound is
  the axis commit with the earlier committer time. AXES-DIFFER marks a row whose axes name different commits.
- VERDICT: LATER (reading after the bound's committer time) · AUTHOR-ONLY (after its author time, not after its committer time)
  · DAY? (no explicit date and the gap over 12 h: a time on the previous day is the likelier reading) · OK.
- EXIT: 2 when the population cannot be read (ls-tree or blame fails, or the counts disagree); 1 when a LATER or AUTHOR-ONLY row
  is not in --known (key: file, token, context); 0 otherwise.
LIMITS (printed with every run): git only (a stamp bounded by a bus post, as P-E1's amend-16, reads OK; so does the stamp of a
draft that a file was pinned from, which is bounded by the draft's commit in the fleet's private record, as DEFLATE-E2, E-C5 and
L4-E5: an O88 read, row 952); .md only; a token whose range end follows an ASCII '-' is not read; a wrong MM-DD (a row range
such as `rows 10-12`) can give a wrong date, so every flagged row is read by hand.
"""
import argparse, os, re, shutil, subprocess, sys, tempfile
from datetime import datetime, date, time, timedelta, timezone
from zoneinfo import ZoneInfo

ZONE = ZoneInfo('America/Los_Angeles')
TOKEN = re.compile(r'(\d{1,2}):([0-5])([0-9x])(?::([0-5]\d))?(?![0-9])')
TZ = re.compile(r'\s*(?:[–—-]\s*\d{1,2}:[0-5][0-9x](?::[0-5]\d)?\s*)?(PST|PDT|UTC|Z|[+-]\d{4})(?![A-Za-z0-9])')
DATE = re.compile(r'(?<![0-9A-Za-z])(?:(20\d\d)-)?(1[0-2])-([0-3]\d)(?![0-9])')
GUARD = set('0123456789:.-_/+') | set('ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz')
ISO_T = re.compile(r'20\d\d-[01]\d-[0-3]\dT$')
FIXED = {'PST': timezone(timedelta(hours=-8)), 'PDT': timezone(timedelta(hours=-7)), 'UTC': timezone.utc, 'Z': timezone.utc}
LIMITS = ('LIMITS: git only (a stamp bounded by a bus post reads OK, and so does a pinned draft\'s stamp that only the draft\'s '
          'commit in the fleet\'s private record bounds); .md files only; a range end after an ASCII "-" is not read; '
          'an MM-DD that is not a date can give a wrong date; every flagged row is read by hand')


def git(repo, *args, check=True):
    p = subprocess.run(['git', '-C', repo, *args], capture_output=True)
    if check and p.returncode != 0:
        raise RuntimeError(f'git {" ".join(args[:3])} rc {p.returncode}: {p.stderr.decode(errors="replace").strip()[:200]}')
    return p.stdout


def guard_ok(line, s):
    if s == 0:
        return True
    ch = line[s - 1]
    if ch == 'T' and ISO_T.search(line[:s]):
        return True
    return ch not in GUARD


def first_second(mt, mu, ss):
    return (mt * 10 + (0 if mu == 'x' else int(mu)), int(ss) if ss else 0)


def nearest_date(line, s, e):
    best = None
    for m in DATE.finditer(line):
        mo, dd = int(m.group(2)), int(m.group(3))
        if not 1 <= dd <= 31:
            continue
        if m.end() <= s:
            dist = s - m.end()
            if dist > 40:
                continue
        elif m.start() >= e:
            dist = m.start() - e
            if dist > 25:
                continue
        else:
            continue
        if best is None or dist < best[0]:
            try:
                best = (dist, date(int(m.group(1) or 2026), mo, dd), m.group(0))
            except ValueError:
                continue
    return best


def zone_of(line, e):
    m = TZ.match(line, e)
    if not m:
        return None
    z = m.group(1)
    if z in FIXED:
        return z, FIXED[z]
    sign = -1 if z[0] == '-' else 1
    return z, timezone(sign * timedelta(hours=int(z[1:3]), minutes=int(z[3:5])))


def instant(d, hh, mm, ss, tz):
    if tz is not None:
        return datetime.combine(d, time(hh, mm, ss), tzinfo=tz).timestamp()
    return min(datetime.combine(d, time(hh, mm, ss), tzinfo=ZONE).replace(fold=f).timestamp() for f in (0, 1))


def tokens(line):
    for m in TOKEN.finditer(line):
        s, e = m.start(), m.end()
        hh = int(m.group(1))
        if hh >= 24:
            continue
        if not guard_ok(line, s):
            continue
        yield m, s, e, hh


def blame(repo, rev, path):
    out = git(repo, 'blame', '--porcelain', rev, '--', path).decode('utf-8', 'replace').split('\n')
    lines, meta, cur = {}, {}, None
    i = 0
    while i < len(out):
        h = out[i].split(' ')
        if len(h) >= 3 and re.fullmatch(r'[0-9a-f]{40}', h[0]):
            cur = h[0]
            lines[int(h[2])] = cur
            meta.setdefault(cur, {})
            i += 1
            while i < len(out) and not out[i].startswith('\t'):
                k, _, v = out[i].partition(' ')
                if k in ('author-time', 'committer-time'):
                    meta[cur][k] = int(v)
                i += 1
        i += 1
    return lines, meta


_cache = {}


def commit_times(repo, sha):
    if sha not in _cache:
        a, c = git(repo, 'log', '-1', '--format=%at %ct', sha).decode().split()
        _cache[sha] = (int(a), int(c))
    return _cache[sha]


def pickaxe(repo, rev, path, ctx):
    out = git(repo, 'log', '--follow', '--format=%H', '-S' + ctx, rev, '--', path, check=False).decode().split()
    return out[-1] if out else None


def fmt_gap(sec):
    sign = '+' if sec >= 0 else '-'
    sec = abs(int(sec))
    return f'{sign}{sec // 3600}:{sec % 3600 // 60:02d}:{sec % 60:02d}'


def local(ts):
    return datetime.fromtimestamp(ts, ZONE).strftime('%Y-%m-%d %H:%M:%S %Z')


def family(path):
    d, _, b = path.rpartition('/')
    stem = re.split(r'[-_.0-9]', b, maxsplit=1)[0] or b
    return f'{d}/{stem}' if d else stem


def census(repo, rev, out_rows):
    files = [f for f in git(repo, 'ls-tree', '-r', '--name-only', rev).decode().splitlines() if f.endswith('.md')]
    per_file = {}
    for path in files:
        text = git(repo, 'show', f'{rev}:{path}').decode('utf-8', 'replace').split('\n')
        bl, meta = None, None
        n = 0
        for ln, line in enumerate(text, 1):
            for m, s, e, hh in tokens(line):
                n += 1
                if bl is None:
                    bl, meta = blame(repo, rev, path)
                a1 = bl.get(ln)
                ctx = line[max(0, s - 12):e + 12]
                a2 = pickaxe(repo, rev, path, ctx)
                cands = [x for x in (a1, a2) if x]
                if not cands:
                    raise RuntimeError(f'no commit carries {path}:{ln}')
                bound = min(cands, key=lambda x: (commit_times(repo, x)[1], commit_times(repo, x)[0], x != a1))
                a_ts, c_ts = commit_times(repo, bound)
                axes = 'AXIS2-NONE' if a2 is None else ('SAME' if a2 == a1 else 'AXES-DIFFER')
                mm, ss = first_second(int(m.group(2)), m.group(3), m.group(4))
                d = nearest_date(line, s, e)
                z = zone_of(line, e)
                day = d[1] if d else datetime.fromtimestamp(a_ts, ZONE).date()
                r = instant(day, hh, mm, ss, z[1] if z else None)
                if r > c_ts:
                    v = 'LATER'
                elif r > a_ts:
                    v = 'AUTHOR-ONLY'
                else:
                    v = 'OK'
                if v != 'OK' and d is None and r - a_ts > 12 * 3600:
                    v = 'DAY?'
                out_rows.append({
                    'verdict': v, 'family': family(path), 'file': path, 'line': ln, 'token': m.group(0),
                    'date': d[2] if d else 'commit', 'zone': z[0] if z else 'LA', 'reading': local(r),
                    'blame': (a1 or '-')[:10], 'axis2': (a2 or '-')[:10], 'axes': axes,
                    'author': local(a_ts), 'committer': local(c_ts), 'gap_c': fmt_gap(r - c_ts), 'gap_a': fmt_gap(r - a_ts),
                    'ctx': ctx.replace('\t', ' '), 'excerpt': line.strip().replace('\t', ' ')[:140]})
        per_file[path] = n
    return files, per_file


COLS = ['verdict', 'family', 'file', 'line', 'token', 'date', 'zone', 'reading', 'blame', 'axis2', 'axes', 'author',
        'committer', 'gap_c', 'gap_a', 'known', 'ctx', 'excerpt']


def read_known(path):
    known = {}
    if not path:
        return known
    with open(path, encoding='utf-8') as f:
        for i, row in enumerate(f):
            if i == 0 or not row.strip():
                continue
            p = row.rstrip('\n').split('\t')
            known[(p[0], p[1], p[2])] = p[3]
    return known


def run(repo, rev, known_path, out_path):
    try:
        sha = git(repo, 'rev-parse', rev).decode().strip()
        rows = []
        files, per_file = census(repo, rev, rows)
        ls = sum(1 for f in git(repo, 'ls-tree', '-r', '--name-only', rev).decode().splitlines() if f.endswith('.md'))
    except RuntimeError as ex:
        print(f'UNREADABLE: {ex}')
        return 2
    known = read_known(known_path)
    new = 0
    for r in rows:
        r['known'] = known.get((r['file'], r['token'], r['ctx']), '-')
        if r['verdict'] in ('LATER', 'AUTHOR-ONLY') and r['known'] == '-':
            new += 1
    if out_path:
        with open(out_path, 'w', encoding='utf-8') as f:
            f.write('\t'.join(COLS) + '\n')
            for r in rows:
                f.write('\t'.join(str(r[c]).replace('\t', ' ') for c in COLS) + '\n')
    print(f'REV {rev} = {sha}')
    print(f'FILES census={len(files)} ls-tree={ls} {"EQUAL" if len(files) == ls else "DIFFER"}')
    for path in files:
        print(f'FILE {per_file[path]}\t{path}')
    fams = sorted({r['family'] for r in rows})
    print('FAMILY\ttokens\tLATER\tAUTHOR-ONLY\tDAY?\tOK')
    for fa in fams:
        rs = [r for r in rows if r['family'] == fa]
        print('FAMILY\t' + '\t'.join([fa, str(len(rs))] + [str(sum(r['verdict'] == v for r in rs))
                                                          for v in ('LATER', 'AUTHOR-ONLY', 'DAY?', 'OK')]))
    for r in rows:
        if r['verdict'] != 'OK':
            print(f"{r['verdict']}\t{r['file']}:{r['line']}\t{r['token']}\treading {r['reading']}\tbound {r['committer']}"
                  f"\tgap_c {r['gap_c']}\tgap_a {r['gap_a']}\t{r['axes']}\tknown {r['known']}")
    tot = {v: sum(r['verdict'] == v for r in rows) for v in ('LATER', 'AUTHOR-ONLY', 'DAY?', 'OK')}
    print(f"TOTAL tokens={len(rows)} " + ' '.join(f'{k}={v}' for k, v in tot.items()) + f' unknown-flagged={new}')
    print(LIMITS)
    if len(files) != ls:
        return 2
    return 1 if new else 0


# ---------------------------------------------------------------- selftest
ARMS = [
    # name, file text, author date, committer date, expected [(token, verdict)]
    ('A1', 'Written ~12:1x.\n', '2026-11-02T12:04:00-08:00', None, [('12:1x', 'LATER')]),
    ('A2', 'Written 12:05 PST.\n', '2026-11-02T12:05:30-08:00', None, [('12:05', 'OK')]),
    ('A3', 'Written 12:15 PST.\n', '2026-11-02T12:00:00-08:00', '2026-11-02T12:30:00-08:00', [('12:15', 'AUTHOR-ONLY')]),
    ('A4', 'Written 2026-11-01 23:55 PST.\n', '2026-11-02T00:10:00-08:00', None, [('23:55', 'OK')]),
    ('A5', 'Written 23:55.\n', '2026-11-02T00:10:00-08:00', None, [('23:55', 'DAY?')]),
    ('A6', 'Written 01:35.\n', '2026-11-01T01:40:00-07:00', None, [('01:35', 'OK')]),
    ('A7', 'See RESULTS-16:39 and S2:13.\n', '2026-11-02T12:00:00-08:00', None, []),
    ('A9', 'Written 11:50 PST.\n', '2026-11-02T12:00:00-08:00', None, [('11:50', 'OK')]),
    ('A10', 'Written 02:15.\n', '2026-11-01T01:50:00-08:00', None, [('02:15', 'LATER')]),
    ('A11', 'Landed 20:30 UTC.\n', '2026-11-02T12:35:00-08:00', None, [('20:30', 'OK')]),
    ('A12', 'Gap +20:37 and +0:38.\n', '2026-11-02T12:00:00-08:00', None, []),
]
A8 = ('A8', "Pinned 12:20 PST, before the arm's first file.\n", '2026-11-02T12:00:00-08:00',
      "Pinned 12:20 PST, before the arm's first proof.\n", '2026-11-02T12:40:00-08:00', [('12:20', 'LATER', 'AXES-DIFFER')])


def selftest():
    tmp = tempfile.mkdtemp(prefix='stamp950-')
    try:
        env = dict(os.environ, GIT_CONFIG_GLOBAL='/dev/null', GIT_CONFIG_NOSYSTEM='1')

        def g(*a, ad=None, cd=None):
            e = dict(env)
            if ad:
                e['GIT_AUTHOR_DATE'] = ad
                e['GIT_COMMITTER_DATE'] = cd or ad
            subprocess.run(['git', '-C', tmp, '-c', 'user.name=selftest', '-c', 'user.email=selftest@example.invalid',
                            '-c', 'commit.gpgsign=false', '-c', 'core.hooksPath=/dev/null', *a],
                           check=True, capture_output=True, env=e)
        g('init', '-q', '-b', 'main')
        for name, text, ad, cd, _ in ARMS:
            with open(os.path.join(tmp, name + '.md'), 'w') as f:
                f.write(text)
            g('add', name + '.md')
            g('commit', '-q', '-m', name, ad=ad, cd=cd)
        name, t1, d1, t2, d2, _ = A8
        for text, d in ((t1, d1), (t2, d2)):
            with open(os.path.join(tmp, name + '.md'), 'w') as f:
                f.write(text)
            g('add', name + '.md')
            g('commit', '-q', '-m', name, ad=d)
        rows = []
        census(tmp, 'HEAD', rows)
        fails = 0
        expect = [(n, [(t, v) for t, v in ex]) for n, _, _, _, ex in ARMS]
        expect.append((A8[0], [(t, v) for t, v, _ in A8[5]]))
        order = ['A1', 'A2', 'A3', 'A4', 'A5', 'A6', 'A7', 'A8', 'A9', 'A10', 'A11', 'A12']
        exd = dict(expect)
        for n in order:
            got = [(r['token'], r['verdict']) for r in rows if r['file'] == n + '.md']
            ok = got == exd[n]
            if n == 'A8' and ok:
                ok = all(r['axes'] == 'AXES-DIFFER' for r in rows if r['file'] == 'A8.md')
                got = got + [r['axes'] for r in rows if r['file'] == 'A8.md']
            fails += not ok
            print(f'ARM {n}\texpect {exd[n]}\tgot {got}\t{"ok" if ok else "FAIL"}')
        print(f'SELFTEST {len(order) - fails} of {len(order)}')
        return 0 if fails == 0 else 1
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--repo', default='.')
    ap.add_argument('--rev', default='HEAD')
    ap.add_argument('--known')
    ap.add_argument('--out')
    ap.add_argument('--selftest', action='store_true')
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    return run(a.repo, a.rev, a.known, a.out)


if __name__ == '__main__':
    sys.exit(main())
