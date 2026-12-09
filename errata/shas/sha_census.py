#!/usr/bin/env python3
"""sha_census.py: every commit-shaped token in the tracked .md files of this repository at a rev, classified by whether a
public reader can open the commit it names (STATUS row 955, after a non-author read of #151, its NOTE 1).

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
            "resolve(s) nowhere", "on no ref", "local <sha>", or LOCAL in capitals). A mark marks every token in its window,
            even with another commit-shaped token between them (a list that shares one mark, or a mark meant for the other
            cite), so such a cite is read by eye
  HASH      the 16 characters before the token name a non-commit hash ("blob", "sha256", "hash-object", "tree ", "shasum")
  PRIVATE   a commit in a --private object store (existence only: `git cat-file --batch-check`), not public, not mapped,
            not marked: a reader cannot open it and nothing tells them so
  NOWHERE   none of the above and no commit in any store given: a file hash, bytes, or a commit of a repository not given
  FORGE     with --forge: a PRIVATE token the forge serves anyway as a commit of a named repository (unreferenced)
KNOWN: a PRIVATE row whose (file, token) is in --known is read by hand; its label is printed and it does not fail the run.
EXIT: 0 when every PRIVATE row is KNOWN; 1 when one is not; 3 when no --private store is given (PRIVATE is unmeasured).
"""
import argparse, bisect, collections, os, re, subprocess, sys, tempfile

TOK = re.compile(r'(?<![0-9A-Za-z_])[0-9a-f]{7,40}(?![0-9A-Za-z_])')
DIGITS = re.compile(r'(?<![0-9A-Za-z_,.])[0-9]{7,40}(?![0-9A-Za-z_]|,[0-9])')
MARK = re.compile(r'(?i:no public|not public|PRIVATE sha|resolves? at a public forge|public (?:twin|rewrite|sha) of|'
                  r'resolves? nowhere|on no ref|\blocal `?[0-9a-f]{7,40})|\bLOCAL\b')
MARKWIN = (80, 200)
HASHCTX = re.compile(r'blob|sha256|hash-object|tree |sha1sum|shasum', re.I)
CLASSES = ('PUBLIC', 'MAPPED', 'MARKED', 'HASH', 'PRIVATE', 'FORGE', 'NOWHERE')
LIMITS = ('LIMITS: .md files only; an all-letter sha is not read; PUBLIC is by the origin refs of the --public clones as '
          'fetched; MARKED is a phrase near the token, not a check that the phrase is true or meant for that token (a '
          'mark marks every token in its window, even with another commit-shaped token between them: such a cite is read '
          'by eye); PRIVATE and NOWHERE rest on the '
          '--private stores given (the split is the author\'s, and a reader without them sees one class); every PRIVATE row '
          'is read by hand')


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
            for m in list(TOK.finditer(unit)) + list(DIGITS.finditer(unit)):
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
                elif MARK.search(unit[max(0, m.start() - MARKWIN[0]):m.end() + MARKWIN[1]]):
                    cls = 'MARKED'
                elif HASHCTX.search(unit[max(0, m.start() - 16):m.start()]):
                    cls = 'HASH'
                else:
                    cls = 'OPEN'
                ctx = unit[max(0, m.start() - 60):m.end() + 60].replace('\t', ' ')
                rows.append([cls, f, line_at(marks, m.start()), tok, '', ctx])
    where = {}
    ask = sorted({r[3] for r in rows if r[0] in ('OPEN', 'MARKED') or r[3].isdigit()})
    for d in private:
        for t in commits_in(d, [t for t in ask if t not in where]):
            where[t] = os.path.basename(os.path.normpath(d))
    keep = []
    for r in rows:
        if r[3].isdigit() and r[3] not in where:
            continue
        if r[0] == 'MARKED' and private and r[3] not in where:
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
    known = {}
    if path:
        for line in open(path, encoding='utf-8'):
            if line.startswith('file\t') or not line.strip():
                continue
            p = line.rstrip('\n').split('\t')
            known[(p[0], p[1])] = p[2] if len(p) > 2 else ''
    return known


def run(repo, rev, public, private, forge_repos, known_path, out_path):
    rev, nfiles, rows = census(repo, rev, public, private, forge_repos)
    known = read_known(known_path)
    c = collections.Counter(r[0] for r in rows)
    unknown = 0
    for r in rows:
        if r[0] == 'PRIVATE':
            label = known.get((r[1], r[3]))
            if label is None:
                unknown += 1
            print(f'PRIVATE\t{r[1]}:{r[2]}\t{r[3]}\t{r[4]}\t' + (f'known {label}' if label is not None else 'UNKNOWN'))
    if out_path:
        with open(out_path, 'w', encoding='utf-8') as o:
            o.write('class\tfile\tline\ttoken\tstore\tcontext\n')
            for r in rows:
                o.write('\t'.join(str(x) for x in r) + '\n')
    print(f'REV {rev}')
    print(f'FILES {nfiles} TOKENS {len(rows)} DISTINCT {len({r[3] for r in rows})}')
    print('CLASSES ' + ' '.join(f'{k}={c[k]}' for k in CLASSES) + f' unknown-private={unknown}')
    print(LIMITS)
    if not private:
        print('UNMEASURED: no --private store given, so PRIVATE cannot be told from NOWHERE')
        return 3
    return 1 if unknown else 0


# ---------------------------------------------------------------- selftest
def selftest():
    """Each arm is one .md file in a scratch repository; its expected classes are derived from the fixture commits."""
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
