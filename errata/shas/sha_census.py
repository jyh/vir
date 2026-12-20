#!/usr/bin/env python3
"""sha_census.py: every commit-shaped token in the tracked .md files of this repository at a rev, classified by whether a
public reader can open the commit it names (STATUS row 955, after a non-author read of #151, its NOTE 1; the CHECK class and
the KNOWN cite count are row 956's, after a non-author read of #152, its LOW 1 and NOTE 2; the `local <sha>` region, the
ASCII cites column and the A17-A19, K5-K6 and R1-R2 arms are row 957's, after a non-author read of #153; the tie rule's
words and the A20 arm are row 958's, after a non-author read of #154, its LOW 1; the A21 arm, the reverse tie, is row 959's,
after a non-author read of #155, its LOW 2; the A22 arm, the near tie, is row 962's, after a non-author read of #156, its
NOTE 1; the A23 arm, the sweep over every pair of distances the window allows, is row 964's, after a non-author read of
#160, its NOTE F2, and that arm's check of its own pair count after one of #161, its LOW F2; the A24-A27 arms,
the window's edges, two marks on one side and the mark that holds the token, are row 966's, after its NOTE F3, and so is
A23's comparison of the pairs themselves, after two later reads of #161).

usage:
  sha_census.py --repo DIR --rev REV --public DIR [--public DIR ...] [--private DIR ...] [--forge OWNER/REPO ...]
                [--known TSV] [--out TSV]
  sha_census.py --selftest

TOKEN: 7-40 lowercase hex characters that are not part of a longer word, number or path token, with at least one digit.
  An all-letter sha is not read. An all-digit token is kept only if it names a commit in a --private store and is not
  public (most are numbers).
UNIT: a table row (a line starting with "|") is one unit; other consecutive non-blank lines form one paragraph unit, joined
  by single spaces, so a mark wrapped onto the next line still counts. A row reports the token's own line.
CLASSES (first match wins):
  PUBLIC    a prefix of a commit reachable from an origin ref of a --public clone (`git rev-list --remotes=origin`)
  MAPPED    a prefix match with a column-1 sha of a tracked *SHA-MAP.tsv at the rev (the private side of a mapped pair)
  MARKED    a phrase within 80 characters before or 200 after the token, in its unit, tells the reader the commit is not
            public ("no public", "not public", "PRIVATE sha", "resolve(s) at a public forge", "public twin/rewrite/sha of",
            "resolve(s) nowhere", "on no ref", "local <sha>", or LOCAL in capitals), and no other commit-shaped token (a
            TOKEN with a digit, not all digits, not this one) stands between the token and the mark nearest it, or
            inside that mark (the sha of "local <sha>"); of two marks at the same distance, the one before the token
            is the nearest
  CHECK     as MARKED, but another commit-shaped token stands between the token and its nearest mark, or inside it: a
            list that shares one mark, or a mark meant for the other cite. Each CHECK row is read by eye and labelled in
            --known
  HASH     the 16 characters before the token name a non-commit hash ("blob", "sha256", "hash-object", "tree ", "shasum")
  PRIVATE   a commit in a --private object store (existence only: `git cat-file --batch-check`), not public, not mapped,
            not marked: a reader cannot open it and nothing tells them so
  NOWHERE   none of the above and no commit in any store given: a file hash, bytes, or a commit of a repository not given
            (a MARKED or CHECK token that is no commit in any store reads NOWHERE)
  FORGE     with --forge: a PRIVATE token the forge serves anyway as a commit of a named repository (unreferenced)
KNOWN: a TSV, file · token · label · cites. A PRIVATE or CHECK row whose (file, token) is in --known was read by hand; its
  label is printed and it does not fail the run, provided `cites` (ASCII digits) equals the number of PRIVATE and CHECK rows
  of that key at the rev. Otherwise, or with no `cites`, every row of the key reads UNKNOWN, so a later unmarked cite is
  never let through.
EXIT: 0 when every PRIVATE and CHECK row is KNOWN; 1 when one is not; 3 when no --private store is given (PRIVATE is
  unmeasured).
"""
import argparse, bisect, collections, os, re, subprocess, sys, tempfile

TOK = re.compile(r'(?<![0-9A-Za-z_])[0-9a-f]{7,40}(?![0-9A-Za-z_])')
DIGITS = re.compile(r'(?<![0-9A-Za-z_,.])[0-9]{7,40}(?![0-9A-Za-z_]|,[0-9])')
MARK = re.compile(r'(?i:no public|not public|PRIVATE sha|resolves? at a public forge|public (?:twin|rewrite|sha) of|'
                  r'resolves? nowhere|on no ref|\blocal `?[0-9a-f]{7,40})|\bLOCAL\b')
MARKWIN = (80, 200)
HASHCTX = re.compile(r'blob|sha256|hash-object|tree |sha1sum|shasum', re.I)
CLASSES = ('PUBLIC', 'MAPPED', 'MARKED', 'CHECK', 'HASH', 'PRIVATE', 'FORGE', 'NOWHERE')
LIMITS = ('LIMITS: .md files only; an all-letter sha is not read; PUBLIC is by the origin refs of the --public clones as '
          'fetched; MARKED is a phrase near the token, not a check that the phrase is true, and a mark with no other '
          'commit-shaped token between it and the token, or inside it, is taken as meant for it; PRIVATE and NOWHERE rest '
          'on the --private stores given (the split is the author\'s, and a reader without them sees one class); every '
          'PRIVATE and CHECK row is read by hand')


def git(repo, *a, inp=None, check=True):
    return subprocess.run(['git', '-C', repo] + list(a), input=inp, capture_output=True, check=check).stdout


def public_set(clones):
    shas = set()
    for d in clones:
        out = git(d, 'rev-list', '--remotes=origin').decode().split()
        print(f'PUBLIC {os.path.basename(os.path.normpath(d))} origin-reachable commits={len(out)}')
        shas.update(out)
    return sorted(shas)


def has_prefix(sorted_shas, tok):
    i = bisect.bisect_left(sorted_shas, tok)
    return i < len(sorted_shas) and sorted_shas[i].startswith(tok)


def commits_in(store, toks):
    """The tokens that name a commit in this object store (one batch-check; existence and type only)."""
    if not toks:
        return set()
    out = git(store, 'cat-file', '--batch-check=%(objectname) %(objecttype)',
              inp=''.join(t + '^{commit}\n' for t in toks).encode()).decode().splitlines()
    return {t for t, o in zip(toks, out) if o.endswith(' commit')}


def units_of(text):
    """(unit text, [(offset in unit, line number)]) for each unit; see UNIT above."""
    units, cur, marks = [], [], []
    for ln, line in enumerate(text.splitlines(), 1):
        if line.lstrip().startswith('|') or not line.strip():
            if cur:
                units.append((' '.join(cur), marks))
                cur, marks = [], []
            if line.strip():
                units.append((line, [(0, ln)]))
            continue
        off = sum(len(c) + 1 for c in cur)
        marks.append((off, ln))
        cur.append(line.strip())
    if cur:
        units.append((' '.join(cur), marks))
    return units


def line_at(marks, off):
    ln = marks[0][1]
    for o, l in marks:
        if o <= off:
            ln = l
    return ln


def mark_class(unit, m, toks):
    """'MARKED' or 'CHECK' when a mark is in the token's window, else None. The mark nearest the token decides (see CLASSES):
    toks are the unit's TOKEN matches, so a foreign token is one the census itself reads. The region searched for one is the
    mark and the text between it and the token, so the sha of a "local <sha>" mark is foreign to its neighbours (row 957).
    The marks are read left to right and a later one replaces the best only when strictly nearer, so on a tie the mark
    before the token decides (row 958, arm A20; row 959, arm A21, the tie where only the region after holds a token; row
    962, arm A22, one character from a tie, where the mark after decides; row 964, arm A23, every pair of distances the
    window allows for one mark before and one after, with LOCAL and `local <sha>` marks; row 966, arms A24-A27, the
    window's edges, two marks on one side, and the mark that holds the token)."""
    lo = max(0, m.start() - MARKWIN[0])
    best = None
    for k in MARK.finditer(unit[lo:m.end() + MARKWIN[1]]):
        ks, ke = k.start() + lo, k.end() + lo
        if ke <= m.start():
            near = (m.start() - ke, (ks, m.start()))  # (distance, region): the mark before the token, and the text between
        elif ks >= m.end():
            near = (ks - m.end(), (m.end(), ke))
        else:
            near = (0, (m.start(), m.start()))  # the mark holds the token ("local <sha>")
        if best is None or near[0] < best[0]:
            best = near
    if best is None:
        return None
    lo_, hi_ = best[1]
    foreign = [t for t in toks if lo_ <= t.start() and t.end() <= hi_ and t.group(0) != m.group(0)
               and re.search(r'[0-9]', t.group(0)) and not t.group(0).isdigit()]
    return 'CHECK' if foreign else 'MARKED'


def census(repo, rev, public, private, forge_repos):
    rev = git(repo, 'rev-parse', rev).decode().strip()
    pub = public_set(public)
    names = git(repo, 'ls-tree', '-r', '--name-only', rev).decode().splitlines()
    mapped = []
    for m in [f for f in names if f.endswith('SHA-MAP.tsv')]:
        n = 0
        for line in git(repo, 'show', f'{rev}:{m}').decode('utf-8', 'replace').splitlines():
            c1 = line.split('\t')[0].strip()
            if not line.startswith('#') and re.fullmatch(r'[0-9a-f]{7,40}', c1):
                mapped.append(c1)
                n += 1
        print(f'MAP {m} column-1 shas={n}')
    files = [f for f in names if f.endswith('.md')]
    rows = []
    for f in files:
        for unit, marks in units_of(git(repo, 'show', f'{rev}:{f}').decode('utf-8', 'replace')):
            toks = list(TOK.finditer(unit))
            for m in toks + list(DIGITS.finditer(unit)):
                tok = m.group(0)
                digits = tok.isdigit()
                if (digits and m.re is TOK) or not re.search(r'[0-9]', tok):
                    continue
                if has_prefix(pub, tok):
                    if digits:
                        continue
                    cls = 'PUBLIC'
                elif any(x.startswith(tok) or tok.startswith(x) for x in mapped):
                    cls = 'MAPPED'
                elif mk := mark_class(unit, m, toks):
                    cls = mk
                elif HASHCTX.search(unit[max(0, m.start() - 16):m.start()]):
                    cls = 'HASH'
                else:
                    cls = 'OPEN'
                ctx = unit[max(0, m.start() - 60):m.end() + 60].replace('\t', ' ')
                rows.append([cls, f, line_at(marks, m.start()), tok, '', ctx])
    where = {}
    ask = sorted({r[3] for r in rows if r[0] in ('OPEN', 'MARKED', 'CHECK') or r[3].isdigit()})
    for d in private:
        for t in commits_in(d, [t for t in ask if t not in where]):
            where[t] = os.path.basename(os.path.normpath(d))
    keep = []
    for r in rows:
        if r[3].isdigit() and r[3] not in where:
            continue
        if r[0] in ('MARKED', 'CHECK') and private and r[3] not in where:
            r[0] = 'NOWHERE'  # a mark near a token that is no commit on this box (a file hash beside a marked sha) marks nothing
        if r[0] == 'OPEN':
            r[0] = 'PRIVATE' if r[3] in where else 'NOWHERE'
            r[4] = where.get(r[3], '')
        keep.append(r)
    for r in keep:
        if r[0] == 'PRIVATE':
            for fr in forge_repos:
                p = subprocess.run(['gh', 'api', f'repos/{fr}/commits/{r[3]}', '--jq', '.sha'], capture_output=True, text=True)
                if p.returncode == 0 and p.stdout.strip().startswith(r[3]):
                    r[0], r[4] = 'FORGE', fr
                    break
    return rev, len(files), keep


def read_known(path):
    """{(file, token): (label, cites)}; cites is None when the row has no fourth column of ASCII digits."""
    known = {}
    if path:
        for line in open(path, encoding='utf-8'):
            if line.startswith('file\t') or not line.strip():
                continue
            p = line.rstrip('\n').split('\t')
            cites = int(p[3]) if len(p) > 3 and re.fullmatch(r'[0-9]+', p[3]) else None
            known[(p[0], p[1])] = (p[2] if len(p) > 2 else '', cites)
    return known


def judge(rows, known):
    """(row, verdict) for each PRIVATE or CHECK row, in order; a verdict starts 'known' or 'UNKNOWN' (see KNOWN)."""
    held = [r for r in rows if r[0] in ('PRIVATE', 'CHECK')]
    n = collections.Counter((r[1], r[3]) for r in held)
    out = []
    for r in held:
        k = known.get((r[1], r[3]))
        if k is None:
            v = 'UNKNOWN'
        elif k[1] is None:
            v = 'UNKNOWN (its KNOWN row has no cite count)'
        elif k[1] != n[(r[1], r[3])]:
            v = f'UNKNOWN (its KNOWN row counts {k[1]} cites; the census finds {n[(r[1], r[3])]})'
        else:
            v = f'known {k[0]}'
        out.append((r, v))
    return out


def run(repo, rev, public, private, forge_repos, known_path, out_path):
    rev, nfiles, rows = census(repo, rev, public, private, forge_repos)
    known = read_known(known_path)
    c = collections.Counter(r[0] for r in rows)
    unknown = collections.Counter()
    for r, v in judge(rows, known):
        if v.startswith('UNKNOWN'):
            unknown[r[0]] += 1
        print(f'{r[0]}\t{r[1]}:{r[2]}\t{r[3]}\t{r[4]}\t{v}')
    if out_path:
        with open(out_path, 'w', encoding='utf-8') as o:
            o.write('class\tfile\tline\ttoken\tstore\tcontext\n')
            for r in rows:
                o.write('\t'.join(str(x) for x in r) + '\n')
    print(f'REV {rev}')
    print(f'FILES {nfiles} TOKENS {len(rows)} DISTINCT {len({r[3] for r in rows})}')
    print('CLASSES ' + ' '.join(f'{k}={c[k]}' for k in CLASSES) +
          f' unknown-private={unknown["PRIVATE"]} unknown-check={unknown["CHECK"]}')
    print(LIMITS)
    if not private:
        print('UNMEASURED: no --private store given, so PRIVATE cannot be told from NOWHERE')
        return 3
    return 1 if sum(unknown.values()) else 0


# ---------------------------------------------------------------- selftest
def selftest():
    """Each arm is one .md file in a scratch repository; its expected classes are derived from the fixture commits. A23 (row
    964) instead calls mark_class on crafted units, one per pair of distances, and its expected class is the CLASSES rule;
    A24-A27 (row 966) do the same on seven units."""
    with tempfile.TemporaryDirectory() as tmp:
        pubr, privr, doc = (os.path.join(tmp, n) for n in ('pub', 'priv', 'doc'))
        env = ['-c', 'user.name=selftest', '-c', 'user.email=selftest@example.invalid']

        def mk(d, tag, done, cap=600):
            """Commits in a new repository (messages carry the tag, so two repositories never share a commit) until
            done(shas) holds; at most cap commits."""
            os.makedirs(d)
            subprocess.run(['git', 'init', '-q', d], check=True)
            shas = []
            while not done(shas) and len(shas) < cap:
                subprocess.run(['git', '-C', d] + env + ['commit', '-q', '--allow-empty', '-m', f'{tag}{len(shas)}'],
                               check=True)
                shas.append(git(d, 'rev-parse', 'HEAD').decode().strip())
            return shas

        def mixed(s):
            return re.search(r'[a-f]', s[:9]) and re.search(r'[0-9]', s[:9])
        P = mk(pubr, 'public ', lambda s: any(mixed(x) for x in s))
        P = [x for x in P if mixed(x)] + [x for x in P if not mixed(x)]  # P[0] is mixed: its 9-prefix is a hex token
        git(pubr, 'update-ref', 'refs/remotes/origin/main', git(pubr, 'rev-parse', 'HEAD').decode().strip())

        def has_digit_commit(s):  # an all-digit 7-prefix commit that is not one of the six mixed ones the arms use
            m = [x for x in s if mixed(x)][:7]
            return len(m) >= 7 and any(x[:7].isdigit() and x not in m for x in s)
        Q = mk(privr, 'private ', has_digit_commit)
        q = [s for s in Q if mixed(s)][:7]
        assert not set(P) & set(Q), 'fixture: a commit is in both repositories'
        mk(doc, 'doc ', lambda s: True)
        arms = {
            'A1-public.md': (f'see {P[0][:9]} here\n', [('PUBLIC', P[0][:9])]),
            'A2-mapped.md': (f'see {q[0][:9]} here\n', [('MAPPED', q[0][:9])]),
            'A3-marked.md': (f'see {q[1][:9]} *(a commit with no public copy)*\n', [('MARKED', q[1][:9])]),
            'A4-wrapped.md': (f'see {q[2][:9]} and the\nnote: it is not public\n', [('MARKED', q[2][:9])]),
            'A5-private.md': (f'line one\nsee {q[3][:9]} here\n', [('PRIVATE', q[3][:9])]),
            'A6-hash.md': ('file sha256 3fa9c1d2e4b5a697 here\n', [('HASH', '3fa9c1d2e4b5a697')]),
            'A7-nowhere.md': ('bytes 48c7c078563412 here\n', [('NOWHERE', '48c7c078563412')]),
            'A8-number.md': ('a count of 1234567 and 2026120 here\n', []),
            'A9-far-mark.md': (f'see {q[4][:9]} ' + 'x' * 210 + ' no public copy\n', [('PRIVATE', q[4][:9])]),
            'A10-table.md': (f'| {q[5][:9]} | a |\n| b | not public |\n', [('PRIVATE', q[5][:9])]),
            'A12-local.md': (f'after the theory (local {q[1][:9]}) and\n', [('MARKED', q[1][:9])]),
            'A13-on-no-ref.md': (f'the post cited {q[2][:9]}, which is on no ref here\n', [('MARKED', q[2][:9])]),
            'A14-hash-near-mark.md': (f'hash 7b3991cce6a9e706, tools {q[3][:9]} *(no public copy)*\n',
                                      [('NOWHERE', '7b3991cce6a9e706'), ('MARKED', q[3][:9])]),
            'A15-shared-mark.md': (f'see {q[6][:9]} and {q[5][:9]} *(no public copy)*\n',
                                   [('CHECK', q[6][:9]), ('MARKED', q[5][:9])]),
            'A16-two-cites.md': (f'see {q[4][:9]} here\n\nand {q[4][:9]} again\n',
                                 [('PRIVATE', q[4][:9]), ('PRIVATE', q[4][:9])]),
            'A17-two-marks.md': (f'not public: {q[1][:9]}, {q[2][:9]} *(no public copy)*\n',
                                 [('MARKED', q[1][:9]), ('MARKED', q[2][:9])]),
            'A18-local-after.md': (f'see {q[3][:9]} and local {q[5][:9]}\n', [('CHECK', q[3][:9]), ('MARKED', q[5][:9])]),
            'A19-local-before.md': (f'local {q[3][:9]} and {q[5][:9]}\n', [('MARKED', q[3][:9]), ('CHECK', q[5][:9])]),
            # a tie: the second token is as far from the mark after it as from the mark before it (the gap is the first
            # token and its two spaces), and the mark before decides
            'A20-tie.md': (f'not public {q[3][:9]} {q[5][:9]}' + ' ' * (len(q[3][:9]) + 2) + 'not public\n',
                           [('MARKED', q[3][:9]), ('CHECK', q[5][:9])]),
            # the reverse tie (row 959): the first token is as far from the mark before it as from the mark after it (the
            # gap is the second token and its two spaces), only the region after it holds a token, and the mark before decides
            'A21-tie-reverse.md': ('not public' + ' ' * (len(q[5][:9]) + 2) + f'{q[3][:9]} {q[5][:9]} not public\n',
                                   [('MARKED', q[3][:9]), ('MARKED', q[5][:9])]),
            # the near tie (row 962): A21 with the gap one blank longer, so the first token is one character nearer the mark
            # after it, which decides, and the second token stands between; a distance off by one makes it a tie
            'A22-near-tie.md': ('not public' + ' ' * (len(q[5][:9]) + 3) + f'{q[3][:9]} {q[5][:9]} not public\n',
                                [('CHECK', q[3][:9]), ('MARKED', q[5][:9])]),
        }
        dig = next((s for s in Q if s[:7].isdigit() and s not in q), None)
        if dig:
            arms['A11-digits.md'] = (f'tools {dig[:7]} here\n', [('PRIVATE', dig[:7])])
        with open(os.path.join(doc, 'X-SHA-MAP.tsv'), 'w') as fh:
            fh.write(f'# a map\n{q[0]}\t{P[0]}\n')
        for name, (text, _) in arms.items():
            with open(os.path.join(doc, name), 'w') as fh:
                fh.write(text)
        subprocess.run(['git', '-C', doc, 'add', '.'], check=True)
        subprocess.run(['git', '-C', doc] + env + ['commit', '-q', '-m', 'arms'], check=True)
        import contextlib, io
        with contextlib.redirect_stdout(io.StringIO()):
            _, _, rows = census(doc, 'HEAD', [pubr], [privr], [])
        got = collections.defaultdict(list)
        for r in rows:
            got[r[1]].append((r[0], r[3]))
        n = bad = 0
        for name, (_, want) in arms.items():
            n += 1
            ok = sorted(got.get(name, [])) == sorted(want)
            bad += 0 if ok else 1
            print(f'ARM {name}\texpect {sorted(want)}\tgot {sorted(got.get(name, []))}\t{"ok" if ok else "FAIL"}')
        lines = {(r[1], r[3]): r[2] for r in rows}
        n += 1
        ok = lines.get(('A5-private.md', q[3][:9])) == 2
        bad += 0 if ok else 1
        print(f'ARM A5-line\texpect line 2\tgot {lines.get(("A5-private.md", q[3][:9]))}\t{"ok" if ok else "FAIL"}')
        # the KNOWN arms: each writes a TSV and reads it back through read_known, then judges one file's rows
        kp = os.path.join(tmp, 'known.tsv')
        for name, file, tsv_rows, want in (
                ('K1-count-equal', 'A16-two-cites.md', [('A16-two-cites.md', q[4][:9], 'two cites', '2')], 0),
                ('K2-count-short', 'A16-two-cites.md', [('A16-two-cites.md', q[4][:9], 'two cites', '1')], 2),
                ('K3-check-unlabelled', 'A15-shared-mark.md', [], 1),
                ('K4-no-count', 'A16-two-cites.md', [('A16-two-cites.md', q[4][:9], 'two cites')], 2),
                ('K5-count-over', 'A16-two-cites.md', [('A16-two-cites.md', q[4][:9], 'two cites', '3')], 2),
                ('K6-count-superscript', 'A16-two-cites.md', [('A16-two-cites.md', q[4][:9], 'two cites', '²')], 2)):
            with open(kp, 'w', encoding='utf-8') as fh:
                fh.write('file\ttoken\tlabel\tcites\n' + ''.join('\t'.join(t) + '\n' for t in tsv_rows))
            try:
                got_u = sum(v.startswith('UNKNOWN') for _, v in judge([r for r in rows if r[1] == file], read_known(kp)))
            except Exception as e:  # a parse error fails this arm, not the selftest
                got_u = f'raised {type(e).__name__}'
            n += 1
            ok = got_u == want
            bad += 0 if ok else 1
            print(f'ARM {name}\texpect {want} unknown\tgot {got_u}\t{"ok" if ok else "FAIL"}')
        # the run() arms: its exit code, on the fixture repository, with KNOWN rows derived from the fixture's own rows
        held = collections.defaultdict(list)
        for r in rows:
            if r[0] in ('PRIVATE', 'CHECK'):
                held[(r[1], r[3])].append(r[0])
        for name, keys, want in (('R1-run-check-unlabelled', [k for k, v in held.items() if 'CHECK' not in v], 1),
                                 ('R2-run-all-known', list(held), 0)):
            with open(kp, 'w', encoding='utf-8') as fh:
                fh.write('file\ttoken\tlabel\tcites\n' + ''.join(f'{k[0]}\t{k[1]}\tread\t{len(held[k])}\n' for k in keys))
            with contextlib.redirect_stdout(io.StringIO()):
                got_rc = run(doc, 'HEAD', [pubr], [privr], [], kp, None)
            n += 1
            ok = got_rc == want
            bad += 0 if ok else 1
            print(f'ARM {name}\texpect rc {want}\tgot rc {got_rc}\t{"ok" if ok else "FAIL"}')
        # A23, the sweep (row 964): every pair of distances the window allows, through mark_class on crafted units, not
        # files. The mark before is LOCAL at distance b from the token and the mark after is LOCAL at distance a. What makes
        # the two decisions read differently: a second token after the token (when a leaves room for it), else a second
        # token before it (when b does), else a `local <sha>` mark before it, whose own sha is foreign to the token. The
        # filler is '-': after a capital LOCAL, a space and a hex token would match `local <sha>`, which ignores case. The
        # window is the one CLASSES states, not MARKWIN, and each distance is the unit's own offset, not MARK's, so a mutant
        # of either cannot move the arm. The rule: the nearer mark decides, and on a tie the mark before. The pairs
        # reached, each read from its unit, are compared with the window's own set, written a second time here, so a sweep
        # that skips a pair fails even when it repeats another in its place (row 966, addendum 2).
        tA, tB, tS, mk_ = 'abc1234', 'def5678', 'fed8765', 'LOCAL'
        room = len(tB) + 2  # the second token and a '-' on each side
        window = {(b, a) for b in range(1, 81 - len(mk_)) for a in range(1, 201 - len(mk_))}
        seen = set()
        pairs = hits = 0
        miss = None
        for b in range(1, 80 - len(mk_) + 1):
            for a in range(1, 200 - len(mk_) + 1):
                if a >= room:
                    pre, side = mk_ + '-' * b, 'after'
                    u = pre + tA + '-' + tB + '-' * (a - 1 - len(tB)) + mk_
                elif b >= room:
                    pre, side = mk_ + '-' * (b - 1 - len(tB)) + tB + '-', 'before'
                    u = pre + tA + '-' * a + mk_
                else:
                    pre, side = 'local ' + tS + '-' * b, 'before'
                    u = pre + tA + '-' * a + mk_
                sA = len(pre)  # the token's offset; the mark before starts at 0 and the mark after ends the unit
                db = sA - (len(mk_) if u.startswith(mk_) else len('local ' + tS))
                da = len(u) - len(mk_) - (sA + len(tA))
                assert (db, da) == (b, a), ('A23 fixture', b, a, db, da)
                want = 'CHECK' if ('after' if a < b else 'before') == side else 'MARKED'
                try:
                    toks = list(TOK.finditer(u))
                    got = mark_class(u, next(t for t in toks if t.start() == sA), toks)
                except Exception as e:  # a raise is a miss, not a crash of the selftest
                    got = f'raised {type(e).__name__}'
                pairs += 1
                seen.add((db, da))
                if got == want:
                    hits += 1
                elif miss is None:
                    miss = (b, a, side, got, want)
        n += 1
        ok = hits == pairs and seen == window
        bad += 0 if ok else 1
        print(f'ARM A23-sweep\texpect {len(window)} pairs as the rule says\tgot {hits} of {pairs}, reaching {len(seen & window)}'
              f'{"" if miss is None else f", first miss (before, after, side, got, want) {miss}"}\t{"ok" if ok else "FAIL"}')
        # A24-A27 (row 966): what the sweep's one mark before and one mark after leave out. The expected classes are the
        # CLASSES rule's. In A25 to A27 the second token stands where only the wrong decision sees it, so that decision reads
        # CHECK. A24's units hold one token and one mark: a wrong edge reads MARKED where the rule reads no class, or the
        # reverse (row 971, after #165's read, its NOTE F4).
        for name, cases in (
                ('A24-window-edges', [(mk_ + '-' * (80 - len(mk_)) + tA, 'MARKED'), (mk_ + '-' * (81 - len(mk_)) + tA, None),
                                      (tA + '-' * (200 - len(mk_)) + mk_, 'MARKED'),
                                      (tA + '-' * (201 - len(mk_)) + mk_, None)]),
                ('A25-two-after', [(f'{tA}-{mk_}-{tB}-{mk_}', 'MARKED')]),
                ('A26-two-before', [(f'{mk_}-{tB}-{mk_}-{tA}', 'MARKED')]),
                ('A27-holding-mark', [(f'local {tA} local {tB}', 'MARKED')])):
            got = []
            for u, _ in cases:
                try:
                    toks = list(TOK.finditer(u))
                    got.append(mark_class(u, next(t for t in toks if t.group(0) == tA), toks))
                except Exception as e:  # as in A23
                    got.append(f'raised {type(e).__name__}')
            want = [w for _, w in cases]
            n += 1
            ok = got == want
            bad += 0 if ok else 1
            print(f'ARM {name}\texpect {want}\tgot {got}\t{"ok" if ok else "FAIL"}')
        if not dig:
            print('ARM A11-digits\tSKIPPED: no fixture commit has an all-digit 7-prefix this run')
        print(f'SELFTEST arms={n} failed={bad}')
        return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo')
    ap.add_argument('--rev', default='HEAD')
    ap.add_argument('--public', action='append', default=[])
    ap.add_argument('--private', action='append', default=[])
    ap.add_argument('--forge', action='append', default=[])
    ap.add_argument('--known')
    ap.add_argument('--out')
    ap.add_argument('--selftest', action='store_true')
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    if not a.repo or not a.public:
        ap.error('--repo and at least one --public are required')
    return run(a.repo, a.rev, a.public, a.private, a.forge, a.known, a.out)


if __name__ == '__main__':
    sys.exit(main())
