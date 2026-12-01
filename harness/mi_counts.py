#!/usr/bin/env python3
"""mi_counts.py — RESULTS-18's instruments for PREDICTIONS-amend-29 MI1–MI7 (compiler/DECLARATIONS-S3.md Addendum 32).

Every count is read from git objects at a named sha, never from the working tree. Usage:
  python3 -I harness/mi_counts.py all [--base 859bce8] [--head bba9714] [--km2 6217def] [--x86lean DIR]
  python3 -I harness/mi_counts.py mi7 LOG          # the bv_decide control's log (s3/logs/bvc-001.log)
  python3 -I harness/mi_counts.py --selftest       # each arm must go RED on its plant; prints the arm count
Exit: 0 read; 1 a selftest arm failed; 2 an instrument could not read its subject (UNREADABLE, never a verdict).

LIMITS (printed beside the verdicts by `all`):
  - MI4 compares statement TEXT (keyword .. first depth-0 `:=` or depth-0 `|` line), comments removed. A statement whose meaning
    changed through a definition it names, with its own text unchanged, reads SAME: that is what MI4 asks.
  - MI4's roots are the `#print axioms` names in each project's Audit.lean at the base, a set wider than the scored roots.
  - MI6 reads instruction forms written in s3/S3/Lower3.lean. A form built from a size VARIABLE would read UNREAD, not narrow.
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = subprocess.run(['git', '-C', HERE, 'rev-parse', '--show-toplevel'], capture_output=True, text=True,
                      check=True).stdout.strip()
PROJECTS = ('l2', 'compiler', 'bridge', 's3')
PART = {'l2': 'layer', 'compiler': 'S1+S2', 'bridge': 'S3', 's3': 'S3'}
LOG_RE = re.compile(r'^([^/]+)/(?:.*/)?logs/(ml-[^/]*)\.log$')
EXIT_RE = re.compile(r'saltbuild EXIT=(\d+)')
TAG_RE = re.compile(r'\[h(\d+)\]')


def git(*args, repo=REPO):
    return subprocess.run(['git', '-C', repo, *args], capture_output=True, check=True).stdout.decode('utf-8', 'replace')


def ls_tree(sha):
    return git('ls-tree', '-r', '--name-only', sha).splitlines()


def blob(sha, path, repo=REPO):
    return git('show', f'{sha}:{path}', repo=repo)


# ───────────────────────── MI1 / MI2 / MI3 / MI5: logs and commits ─────────────────────────
def classify(name):
    if re.fullmatch(r'ml-\d{3}', name):
        return 'build'
    for pre, cls in (('ml-audit-control-', 'audit-control'), ('ml-audit-', 'audit'), ('ml-mutant-', 'mutant'),
                     ('ml-pin-', 'pin')):
        if name.startswith(pre):
            return cls
    return 'other'


def ml_logs(sha):
    out = []
    for p in ls_tree(sha):
        m = LOG_RE.match(p)
        if m:
            out.append((m.group(1), m.group(2), p))
    return out


def exits_of(text):
    return [int(x) for x in EXIT_RE.findall(text)]


def adding_commits(base, head):
    """{path: (sha, subject)} for every ml- log ADDED by a non-merge commit in base..head."""
    raw = git('log', '--no-merges', '--diff-filter=A', '--name-only', '--format=%x00%H%x09%s', f'{base}..{head}')
    added = {}
    for chunk in raw.split('\x00')[1:]:
        lines = chunk.strip('\n').split('\n')
        sha, _, subj = lines[0].partition('\t')
        for p in lines[1:]:
            if LOG_RE.match(p.strip()):
                added[p.strip()] = (sha, subj)
    return added


def tag_of(subject):
    tags = TAG_RE.findall(subject)
    return int(tags[-1]) if tags else None


def lean_projects_touched(sha):
    files = git('show', '--name-only', '--format=', sha).split()
    return sorted({f.split('/')[0] for f in files if f.endswith('.lean')})


def logs_report(base, head, km2):
    rc = 0
    logs = ml_logs(head)
    base_paths = {p for _, _, p in ml_logs(base)}
    added = adding_commits(base, head)
    print(f'== ml- logs at {head}: {len(logs)} (at base {base}: {len(base_paths)})')
    new_paths = {p for _, _, p in logs} - base_paths
    uncovered = sorted(new_paths - set(added))
    print(f'   coverage: {len(new_paths)} new at head; {len(new_paths) - len(uncovered)} with an adding commit in range; '
          f'uncovered {len(uncovered)}' + (': ' + ' '.join(uncovered) if uncovered else ''))
    if uncovered:
        rc = 2
    by_cls = {}
    builds = []
    for proj, name, path in logs:
        cls = classify(name)
        by_cls.setdefault(cls, []).append((proj, name, path))
        if cls == 'build':
            ex = exits_of(blob(head, path))
            builds.append((proj, name, path, ex))
    # MI1
    print('\n== MI1 (a BUILD = an ml-NNN log with a `saltbuild EXIT=N` line)')
    counted = [b for b in builds if b[3]]
    for proj in sorted({b[0] for b in builds}):
        pb = [b for b in counted if b[0] == proj]
        green = sum(1 for b in pb if b[3][-1] == 0)
        print(f'   {proj:9s} builds {len(pb):3d}  green {green:3d}  red {len(pb) - green:3d}')
    noexit = [b[1] + ' (' + b[0] + ')' for b in builds if not b[3]]
    multi = [b[1] for b in builds if len(b[3]) > 1]
    print(f'   MI1 = {len(counted)}   logs with no EXIT line (not builds): {len(noexit)} {" ".join(noexit)}'
          f'   logs with >1 EXIT line: {len(multi)} {" ".join(multi)}')
    outside = sorted({b[0] for b in builds} - set(PROJECTS))
    print(f'   ml-NNN logs outside {"/".join(PROJECTS)}: {outside or "none"}')
    for cls in ('audit', 'audit-control', 'mutant', 'pin', 'other'):
        items = by_cls.get(cls, [])
        projs = sorted({i[0] for i in items})
        extra = ''
        if cls in ('pin', 'mutant'):
            ex = [exits_of(blob(head, i[2])) for i in items]
            extra = '  EXIT: ' + ' '.join(f'{i[1]}={e[-1] if e else "NONE"}' for i, e in zip(items, ex))
        print(f'   beside: {cls:13s} {len(items):3d}  in {",".join(projs) or "-"}{extra if cls == "pin" else ""}')
    # MI2
    print('\n== MI2 (distinct [h<N>] on non-merge commits in range that ADD an ml- log)')
    commits = {}
    for path, (sha, subj) in added.items():
        name = LOG_RE.match(path).group(2)
        c = commits.setdefault(sha, {'subj': subj, 'tag': tag_of(subj), 'nnn': 0, 'any': 0})
        c['any'] += 1
        c['nnn'] += classify(name) == 'build'
    untagged = [s for s, c in commits.items() if c['tag'] is None]
    for sha, c in sorted(commits.items(), key=lambda kv: (kv[1]['tag'] or 0)):
        print(f'   {sha[:9]} h{c["tag"]}  ml-NNN {c["nnn"]:2d}  any ml- {c["any"]:2d}')
    t_nnn = sorted({c['tag'] for c in commits.values() if c['nnn'] and c['tag'] is not None})
    t_any = sorted({c['tag'] for c in commits.values() if c['tag'] is not None})
    print(f'   MI2 (ml-NNN) = {len(t_nnn)} {["h%d" % t for t in t_nnn]}   (any ml-) = {len(t_any)} {["h%d" % t for t in t_any]}'
          f'   untagged adding commits: {len(untagged)} {" ".join(u[:9] for u in untagged)}')
    if untagged:
        rc = 2
    # MI3
    print('\n== MI3 (MI1 builds by part; a log whose adding commit touches another project\'s .lean is printed with both)')
    firm, alt = {}, {}
    for proj, name, path, ex in counted:
        primary = PART.get(proj, 'other:' + proj)
        sha = added.get(path, (None,))[0]
        touched = lean_projects_touched(sha) if sha else []
        others = sorted({PART.get(p, 'other:' + p) for p in touched} - {primary})
        if others:
            print(f'   {name} ({proj}) commit {sha[:9]} touches .lean in {touched}: {primary} or {"/".join(others)}')
            for o in others:
                alt[o] = alt.get(o, 0) + 1
            alt[primary] = alt.get(primary, 0) + 1
        else:
            firm[primary] = firm.get(primary, 0) + 1
    parts = sorted(set(firm) | set(alt))
    for p in parts:
        print(f'   {p:8s} at least {firm.get(p, 0):3d}  at most {firm.get(p, 0) + alt.get(p, 0):3d}')
    s3min = firm.get('S3', 0)
    rival = max([firm.get(p, 0) + alt.get(p, 0) for p in parts if p != 'S3'] or [0])
    print(f'   MI3: S3 at least {s3min} vs every other part at most {rival}: '
          f'{"S3 takes the most under every attribution" if s3min > rival else "NOT decided by S3 alone"}')
    # MI5
    print(f'\n== MI5 (MI1 builds added by a commit in {km2}^..{head})')
    rng = set(git('rev-list', f'{km2}^..{head}').split())
    in5 = [b[1] for b in counted if added.get(b[2], (None,))[0] in rng]
    pins5 = [i[1] for i in by_cls.get('pin', []) if added.get(i[2], (None,))[0] in rng]
    print(f'   MI5 = {len(in5)} {" ".join(sorted(in5))}   beside: ml-pin in range {len(pins5)}')
    return rc


# ───────────────────────── MI4: statement text ─────────────────────────
def is_ident(ch):
    return ch.isalnum() or ch in "_'!?" or ord(ch) > 127


def clean(text):
    """Comments → spaces (newlines kept); strings and char literals kept whole."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i))
            i = j
            continue
        if text.startswith('/-', i):
            depth, j = 0, i
            while j < n:
                if text.startswith('/-', j):
                    depth += 1
                    j += 2
                elif text.startswith('-/', j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            out.append(re.sub(r'[^\n]', ' ', text[i:j]))
            i = j
            continue
        c = text[i]
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append(text[i:j + 1])
            i = j + 1
            continue
        if c == "'" and (i == 0 or not is_ident(text[i - 1])):
            m = re.match(r"'(\\[^']{1,8}|[^'\\])'", text[i:i + 12])
            if m:
                out.append(m.group(0))
                i += len(m.group(0))
                continue
        out.append(c)
        i += 1
    return ''.join(out)


DECL_RE = re.compile(r'^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)[ \t]+)*'
                     r'(theorem|lemma)[ \t]+([^\s(\[{:⦃⟨]+)', re.M)
SCOPE_RE = re.compile(r'^[ \t]*(?:noncomputable[ \t]+)?(namespace|section|end|mutual)\b[ \t]*([^\s]*)', re.M)
TOP_RE = re.compile(r'(theorem|lemma|def|abbrev|instance|structure|inductive|class|namespace|section|end|open|variable|example'
                    r'|set_option|attribute|mutual|private|protected|noncomputable|@\[|#)')
OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'


def stmt_end(t, j):
    depth, n = 0, len(t)
    while j < n:
        c = t[j]
        if c == '"':
            k = j + 1
            while k < n and t[k] != '"':
                k += 2 if t[k] == '\\' else 1
            j = k + 1
            continue
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0:
            if t.startswith(':=', j):
                return j, 'assign'
            if c == '\n':
                k = j + 1
                while k < n and t[k] in ' \t':
                    k += 1
                if k < n and t[k] == '|':
                    return j, 'match'
                if k == j + 1 and TOP_RE.match(t, k):
                    return j, 'unterminated'
        j += 1
    return n, 'eof'


def decls(text):
    """{qualified name: (raw statement, whitespace-collapsed, how it ended)} for every theorem/lemma."""
    t = clean(text)
    events = [(m.start(), 'scope', m.group(1), m.group(2)) for m in SCOPE_RE.finditer(t)]
    events += [(m.start(1), 'decl', m.group(2), m.end(2)) for m in DECL_RE.finditer(t)]
    stack, out = [], {}
    for pos, kind, a, b in sorted(events, key=lambda e: e[0]):
        if kind == 'scope':
            if a == 'namespace':
                stack.append(b.split('.'))
            elif a in ('section', 'mutual'):
                stack.append([])
            elif stack:
                stack.pop()
            continue
        end, how = stmt_end(t, b)
        raw = t[pos:end].rstrip()
        q = '.'.join([x for s in stack for x in s] + [a])
        key = q if q not in out else q + f'@{pos}'
        out[key] = (raw, ' '.join(raw.split()), how)
    return out


def compare_decls(base_files, head_files):
    """base_files/head_files: {path: text}. Returns [(path, name, status)] for every base declaration."""
    hd = {p: decls(x) for p, x in head_files.items()}
    by_name = {}
    for p, d in hd.items():
        for q in d:
            by_name.setdefault(q, []).append(p)
    res = []
    for p, x in base_files.items():
        for q, (raw, ws, _) in decls(x).items():
            if p in hd and q in hd[p]:
                hraw, hws, _ = hd[p][q]
                st = 'SAME' if hraw == raw else ('WS-ONLY' if hws == ws else 'DIFFER')
            elif by_name.get(q):
                hp = by_name[q][0]
                st = 'MOVED-' + ('SAME' if hd[hp][q][1] == ws else 'DIFFER') + f'→{hp}'
            else:
                st = 'MISSING'
            res.append((p, q, st))
    return res


def lean_files(sha):
    return [p for p in ls_tree(sha) if p.endswith('.lean') and p.split('/')[0] in PROJECTS
            and '/probes/' not in p and '/mutants/' not in p and '/.lake/' not in p]


def roots_at(sha):
    roots = set()
    for proj in PROJECTS:
        try:
            a = blob(sha, f'{proj}/Audit.lean')
        except subprocess.CalledProcessError:
            continue
        roots |= set(re.findall(r'^#print axioms\s+(\S+)', a, re.M))
    return roots


def mi4_report(base, head):
    bf = {p: blob(base, p) for p in lean_files(base)}
    hf = {p: blob(head, p) for p in lean_files(head)}
    res = compare_decls(bf, hf)
    roots = roots_at(base)
    names = {q for _, q, _ in res}
    unmatched = sorted(roots - names)
    counts = {}
    for _, _, st in res:
        counts[st.split('→')[0]] = counts.get(st.split('→')[0], 0) + 1
    print(f'\n== MI4 (statement text of every theorem/lemma at {base}, read at {head})')
    print(f'   files: base {len(bf)}, head {len(hf)}; declarations at base: {len(res)}; by status: {counts}')
    print(f'   audit roots at base: {len(roots)}; matched to a base declaration: {len(roots) - len(unmatched)}; '
          f'unmatched {len(unmatched)} (a def or an instance is printed by an audit too)')
    changed = [r for r in res if not r[2].startswith('SAME') and not r[2].startswith('MOVED-SAME')]
    hit = [r for r in changed if r[1] in roots]
    for p, q, st in changed:
        print(f'   {st:10s} {"ROOT " if q in roots else "     "}{q}  ({p})')
    print(f'   MI4: changed or missing {len(changed)}; of them audit roots {len(hit)}')
    return 0, unmatched


# ───────────────────────── MI6: the emitter's forms ─────────────────────────
BRANCH = {'jmp', 'jcc', 'call', 'ret', 'jcxz', 'loop'}
AI_BRANCH = {'jccA', 'jmpA', 'callA'}


def op_ctors(syntax):
    """{ctor: [param types in order]} from x86lean's `inductive Op where` block."""
    m = re.search(r'^inductive Op where\n(.*?)(?=^\S|\Z)', syntax, re.M | re.S)
    if not m:
        raise RuntimeError('no `inductive Op` in X86/Syntax.lean')
    ctors = {}
    for line in clean(m.group(1)).splitlines():
        mm = re.match(r'\s*\|\s*(\w+)\s*(.*)$', line)
        if not mm:
            continue
        types = []
        for grp in re.findall(r'\(([^()]*)\)', mm.group(2)):
            nm, _, ty = grp.partition(':')
            types += [ty.strip()] * len(nm.split())
        ctors[mm.group(1)] = types
    return ctors


def write_size(sem, ctor, kind=None):
    """The size of what a size-less constructor WRITES, read from its case in X86/Semantics.lean."""
    m = re.search(r'^  \| \.' + ctor + r'\b.*?(?=^  \| \.|\Z)', sem, re.M | re.S)
    if not m:
        return None
    body = m.group(0)
    if kind:
        km = re.search(r'\| \.' + kind + r'\b[^\n]*', body)
        body = km.group(0) if km else ''
    w = re.search(r'(?:writeOperand|setReg)\s+\.(b|w|d|q)\b', body)
    return w.group(1) if w else None


def split_args(t, j, k):
    """Up to k argument atoms of an application starting at t[j]: `.tok`, a bracketed group, or a word."""
    args, n = [], len(t)
    while len(args) < k and j < n:
        while j < n and t[j] in ' \t':
            j += 1
        if j >= n or t[j] in ')]},\n' or t.startswith('++', j):
            break
        if t[j] in OPEN:
            depth, s = 0, j
            while j < n:
                if t[j] in OPEN:
                    depth += 1
                elif t[j] in CLOSE:
                    depth -= 1
                    if depth == 0:
                        j += 1
                        break
                j += 1
            args.append(t[s:j])
        else:
            m = re.match(r'\.?[\w.\']+', t[j:])
            if not m:
                break
            args.append(m.group(0))
            j += len(m.group(0))
    return args


def blocks(t):
    heads = list(re.finditer(r'^(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*'
                             r'(def|abbrev|theorem|instance|structure|inductive)\s+([^\s(\[{:]+)', t, re.M))
    out = {}
    for i, m in enumerate(heads):
        end = heads[i + 1].start() if i + 1 < len(heads) else len(t)
        out[m.group(2)] = (m.group(1), t[m.start():end])
    return out


def reach(bl, start):
    defs = {n for n, (k, _) in bl.items() if k in ('def', 'abbrev')}
    seen, todo = set(), [start]
    while todo:
        n = todo.pop()
        if n in seen or n not in bl:
            continue
        seen.add(n)
        for tok in re.findall(r'(?<![\w.])([A-Za-z_][\w\']*)', bl[n][1]):
            if tok in defs and tok not in seen:
                todo.append(tok)
    return seen


def forms(body, ctors, sem, returns_op):
    """[(form, size)] for every Op application in a def body: after `.op (`/`.op `, or an arm's RHS in a def returning Op."""
    out = []
    for m in re.finditer(r'(?<![\w.])\.(\w+)\b', body):
        c = m.group(1)
        before = body[:m.start()].rstrip()
        if c in AI_BRANCH:
            out.append((c, '-'))
            continue
        if c not in ctors:
            continue
        ctx = before.endswith('.op (') or before.endswith('.op') or (returns_op and before.endswith('=>'))
        if not ctx:
            continue
        types = ctors[c]
        args = split_args(body, m.end(), len(types))
        if c in BRANCH:
            out.append((c, '-'))
            continue
        sz = [args[i].lstrip('.') for i, ty in enumerate(types) if ty == 'Size' and i < len(args)]
        kind = args[0].lstrip('.') if args and types and types[0].endswith('Kind') else None
        if sz:
            size = min(sz, key='bwdq'.index) if all(s in 'bwdq' and len(s) == 1 for s in sz) else 'UNREAD'
        else:
            size = write_size(sem, c, kind) or 'UNREAD'
        out.append((c + (' ' + kind if kind else ''), size))
    return out


def census(lower, ctors, sem, start):
    bl = blocks(clean(lower))
    names = reach(bl, start) if start else set(bl)
    res = []
    for n in sorted(names):
        kind, body = bl[n]
        sig = body.split(':=')[0] if ':=' in body else body.split('\n  |')[0]
        res += [(n, f, s) for f, s in forms(body, ctors, sem, kind == 'def' and re.search(r'→\s*Op\s*$', sig.strip()) is not None)]
    return names, res


def mi6_report(head, x86dir):
    lower = blob(head, 's3/S3/Lower3.lean')
    manifest = json.loads(blob(head, 's3/lake-manifest.json'))
    rev = [p['rev'] for p in manifest['packages'] if p['name'] == 'x86lean'][0]
    try:
        syntax = blob(rev, 'X86/Syntax.lean', repo=x86dir)
        sem = blob(rev, 'X86/Semantics.lean', repo=x86dir)
    except (subprocess.CalledProcessError, FileNotFoundError):
        print(f'\n== MI6 UNREADABLE: x86lean {rev[:9]} not readable at {x86dir}')
        return 2
    ctors = op_ctors(syntax)
    print(f'\n== MI6 (every instruction form in a reach of s3/S3/Lower3.lean at {head}; sizes from x86lean {rev[:9]})')
    rc = 0
    for label, start in (('mopCode (VERDICT)', 'mopCode'), ('mopPre (beside)', 'mopPre'), ('whole emitter (beside)', None)):
        names, res = census(lower, ctors, sem, start)
        tally = {}
        for _, f, s in res:
            tally[(f, s)] = tally.get((f, s), 0) + 1
        narrow = sorted({(f, s) for _, f, s in res if s in ('b', 'w', 'd')})
        unread = sorted({(n, f) for n, f, s in res if s == 'UNREAD'})
        alu = sorted({(f, s) for _, f, s in res if s in ('b', 'w', 'd') and not f.startswith('setcc')})
        print(f'   {label}: {len(names)} defs, {len(res)} form occurrences, {len(tally)} distinct (form, size)')
        print('     ' + ' · '.join(f'{f}/{s}×{k}' for (f, s), k in sorted(tally.items())))
        print(f'     narrow (8/16/32): {narrow or "none"}   narrow excluding setcc: {alu or "none"}   UNREAD: {unread or "none"}')
        if start == 'mopCode':
            print(f'   MI6: {"a narrow form IS in mopCode reach" if narrow else "no narrow form in mopCode reach"}')
            if unread:
                rc = 2
    return rc


# ───────────────────────── MI7: the control's axioms ─────────────────────────
THREE = {'propext', 'Classical.choice', 'Quot.sound'}


def axiom_prints(text):
    out = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        out[m.group(1)] = [a.strip() for a in (m.group(2) or '').split(',') if a.strip()]
    return out


def path_of(axs):
    if 'sorryAx' in axs:
        return 'NOT CLOSED'
    if any('bv_decide' in a or 'ofReduceBool' in a for a in axs):
        return 'SAT'
    if set(axs) <= THREE:
        return 'NORMALISER'
    return 'OTHER'


def mi7_report(log):
    text = open(log, encoding='utf-8', errors='replace').read()
    ex = exits_of(text)
    pr = axiom_prints(text)
    print(f'== MI7 ({os.path.basename(log)}: saltbuild EXIT={ex[-1] if ex else "NONE"}; {len(pr)} axiom prints)')
    reading = {}
    for name, axs in pr.items():
        short = name.split('.')[-1]
        if re.fullmatch(r'(sxW|zxW)_\d+|rep_\d+', short):
            print(f'   tie   {short:20s} {"within the three" if set(axs) <= THREE else "OUTSIDE: " + ",".join(axs)}')
            continue
        reading[short] = path_of(axs)
        print(f'   {"ctrl " if short.startswith("ctl_") else "fact "} {short:20s} {reading[short]:10s} [{", ".join(axs)}]')
    facts = {k: v for k, v in reading.items() if not k.startswith('ctl_')}
    ctl = reading.get('ctl_norm')
    by = {}
    for v in facts.values():
        by[v] = by.get(v, 0) + 1
    print(f'   facts by path: {by}; normaliser control: {ctl}')
    if not pr or ctl is None or ctl == 'SAT':
        verdict = 'UNREACHED'
    elif by.get('SAT'):
        verdict = 'HOLDS'
    else:
        verdict = 'FALSIFIED'
    print(f'   MI7 by Addendum 32\'s rule: {verdict}')
    return 0


# ───────────────────────── selftest ─────────────────────────
def selftest():
    arms, fails = 0, 0

    def arm(name, ok):
        nonlocal arms, fails
        arms += 1
        fails += not ok
        print(f'   {"ok  " if ok else "FAIL"} {name}')

    print('== selftest (each arm is a plant the instrument must SEE)')
    c = clean('theorem a : "x--y" = "x--y" := rfl -- tail\n/- a /- nested -/ -/ theorem b : 1 = 1 := rfl')
    arm('clean keeps a string holding --, drops a line comment', '"x--y"' in c and 'tail' not in c)
    arm('clean drops a NESTED block comment whole', 'nested' not in c and 'theorem b' in c)
    base = ('namespace N\n/-- doc -/\ntheorem foo (x : Nat)\n    (h : x = x) : x = x := by\n  rfl\n'
            'theorem bar : ∀ n : Nat, n + 0 = n\n  | 0 => rfl\n  | n+1 => rfl\nend N\n')
    d = decls(base)
    arm('decls qualifies by namespace and ends `bar` at its `|` line', set(d) == {'N.foo', 'N.bar'} and d['N.bar'][2] == 'match')
    plants = {
        'a plant just before `:=` reads DIFFER': (base.replace('x = x := by', 'x = x ∧ True := by'), 'DIFFER'),
        'a plant inside the proof body reads SAME': (base.replace('  rfl\ntheorem bar', '  exact rfl\ntheorem bar'), 'SAME'),
        'a reflow of the statement reads WS-ONLY': (base.replace('(x : Nat)\n    (h', '(x : Nat) (h'), 'WS-ONLY'),
        'a plant in a multi-line statement\'s first line reads DIFFER': (base.replace('(x : Nat)', '(x : Int)'), 'DIFFER'),
        'a renamed theorem reads MISSING': (base.replace('theorem foo', 'theorem foo2'), 'MISSING'),
    }
    for nm, (head, want) in plants.items():
        st = {q: s for _, q, s in compare_decls({'f.lean': base}, {'f.lean': head})}
        arm(nm, st.get('N.foo') == want and st.get('N.bar') == 'SAME')
    st = {q: s for _, q, s in compare_decls({'f.lean': base}, {'g.lean': base})}
    arm('a moved file reads MOVED-SAME', st.get('N.foo', '').startswith('MOVED-SAME'))
    real, rt, rd = [], '', {}
    for p in lean_files('HEAD'):
        if p.startswith('l2/'):
            rt = blob('HEAD', p)
            rd = decls(rt)
            if len(rd) >= 2:
                real = [p]
                break
    if real:
        q0 = next(iter(rd))
        raw = rd[q0][0]
        planted = rt.replace(raw, raw + ' ∧ True', 1)
        res = compare_decls({real[0]: rt}, {real[0]: planted})
        arm(f'a real file ({real[0]}): one planted statement reads DIFFER, the rest SAME',
            sum(s == 'DIFFER' for _, _, s in res) == 1 and sum(s == 'SAME' for _, _, s in res) == len(res) - 1)
    else:
        arm('a real l2 file has declarations to plant in', False)
    arm('an ml- log with no EXIT line is not a build', exits_of('saltqueue: ticket P1\n') == [] and exits_of('saltbuild EXIT=1') == [1])
    arm('a subject with no [hN] has no tag', tag_of('modint layer, l2') is None and tag_of('x [h106]') == 106)
    syn = ('inductive Op where\n  | bin (k : BinKind) (sz : Size) (dst src : Operand)\n  | setcc (c : Cc) (dst : Operand)\n'
           '  | cext (k : CextKind)\n  | ret\n  deriving Repr\n')
    sem = ('  | .setcc c dst =>\n      (s.writeOperand .b nr dst 1).setRip nr\n  | .cext k =>\n      match k with\n'
           '      | .cqo  => ((s.setReg .q .rdx 0).setRip nr)\n  | .ret => s\n')
    ct = op_ctors(syn)
    arm('op_ctors reads each constructor\'s parameter types', ct.get('bin') == ['BinKind', 'Size', 'Operand', 'Operand'])
    low = ('def h (C : Ctx3) : List AI := [.op (.bin .add .q (.reg .rdx) (.reg .rcx)), .jccA .b C.fault]\n'
           'def mopCode (C : Ctx3) : MOp → List AI\n  | .bin o w => h C ++ [.op (.cext .cqo)]\n'
           'def other (C : Ctx3) : List AI := [.op (.bin .add .d (.reg .rdx) (.reg .rcx))]\n')
    _, r0 = census(low, ct, sem, 'mopCode')
    arm('census: q forms read 64, cqo reads q from semantics, a Cc `.b` is not a size, MOp `.bin o w` is not a form',
        sorted(s for _, _, s in r0) == ['-', 'q', 'q'] and len(r0) == 3)
    _, r1 = census(low.replace('.bin .add .q', '.bin .add .d', 1), ct, sem, 'mopCode')
    arm('census: a planted 32-bit form IN the reach is seen', any(s == 'd' for _, _, s in r1))
    arm('census: a 32-bit form OUTSIDE the reach is not counted', not any(s == 'd' for _, _, s in r0))
    _, r2 = census(low.replace('.op (.cext .cqo)', '.op (.setcc .e (.reg .rdx))'), ct, sem, 'mopCode')
    arm('census: setcc reads 8-bit from its semantics (writeOperand .b)', any(f == 'setcc' and s == 'b' for _, f, s in r2))
    ax = ("'A.f' depends on axioms: [propext,\n Classical.choice,\n Quot.sound,\n A.f._native.bv_decide.ax_1_5]\n"
          "'A.g' depends on axioms: [propext, sorryAx]\n'A.h' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
          "'A.k' does not depend on any axioms\n")
    pr = axiom_prints(ax)
    arm('MI7 reader: a multi-line list with a native axiom reads SAT',
        path_of(pr['A.f']) == 'SAT' and path_of(pr['A.g']) == 'NOT CLOSED' and path_of(pr['A.h']) == 'NORMALISER'
        and path_of(pr['A.k']) == 'NORMALISER')
    print(f'   selftest: {arms} arms, {fails} failed')
    return 1 if fails else 0


def main(argv):
    if argv[:1] == ['--selftest']:
        return selftest()
    if argv[:1] == ['mi7'] and len(argv) == 2:
        return mi7_report(argv[1])
    if argv[:1] != ['all']:
        print(__doc__)
        return 2
    opt = {'--base': '859bce8', '--head': 'bba9714', '--km2': '6217def',
           '--x86lean': os.path.join(REPO, 's3', '.lake', 'packages', 'x86lean')}
    it = iter(argv[1:])
    for a in it:
        opt[a] = next(it)
    base, head, km2 = (git('rev-parse', opt[k]).strip() for k in ('--base', '--head', '--km2'))
    print(f'mi_counts: base {base[:9]} head {head[:9]} K-M2 range from {km2[:9]}')
    rc = logs_report(base, head, km2)
    rc4, _ = mi4_report(base, head)
    rc6 = mi6_report(head, opt['--x86lean'])
    print('\nLIMITS: MI4 reads statement TEXT only, and its roots are a superset taken from the audits; MI6 reads Lower3\'s written '
          'forms, and a size variable would read UNREAD.')
    return max(rc, rc4, rc6)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
