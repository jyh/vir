#!/usr/bin/env python3
"""headline_apps.py — applications per published headline (STATUS row 674): makes a headline that nothing applies VISIBLE
without a refuter pass (the 2026-12-03 L1–L5 statement pass found ten such by hand; rows 671–673 witnessed them).

Every count is read from git objects at a named sha, never from the working tree. Usage:
  python3 -I harness/headline_apps.py [--sha HEAD] [--list harness/HEADLINES-L1L5.tsv]
  python3 -I harness/headline_apps.py --selftest     # each arm is a plant the instrument must SEE; prints the arm count
  python3 -I harness/headline_apps.py --mutants      # one copy per entry of MUTANTS, one shape off in each: each selftest must FAIL
Exit: 0 read; 1 a selftest arm failed; 2 a list row could not be read (its pin is not that declaration: UNREADABLE), or an
argument was refused (a missing value, an unknown option, a --sha that is not a commit, a --repo that is not a repository
or is a directory inside one rather than its top level).

The list (tab-separated): layer, name, decl (path:line of THE declaration), search (the project directories whose .lean files
can apply it: the layer's own and the layers that require it), and optionally a fifth column, the row's source (not read);
any other column count is refused.
TWO AXES per headline, over every tracked .lean file under its search directories at the sha:
  m1  LINES that use the name as an identifier in comment-stripped code (line and nested block comments, docstrings and
      strings removed), the headline's OWN declaration (its pinned line to the next column-0 line: a recursive call is not an
      application) and every `#`-command line (#print, #check, #closure, …) excluded;
  m2  raw token OCCURRENCES of the name in the blob (no comment stripping), the same lines excluded.
  m1 ≤ m2 always; m1 = 0 < m2 means "named only in comments or docstrings".
Each axis is split by path: lib (the library and everything else), wit (any …/probes/…), red (any …/mutants/… or
…/attempts/…, and any probes/Mut*.lean or probes/Ctl*.lean: red controls, their unmutated control twins, and attempts, none of
them a library file or a witness; row 675 met k7/attempts/ (two reds) and nineteen Mut*/Ctl* controls in the compiler arm's
probes/, one of which applies a vacuous driver theorem).
GROUND (row 675), because a library application can sit inside another theorem nothing applies: the E-C2 driver family had
six of its ten each applied once in the library, every time inside the proof of another member, and the chain ended at a
theorem with no application. Each library m1 line is attributed to its enclosing declaration (the nearest column-0
declaration above it), and over the list: GROUNDED = a CLOSED probe declaration (column `wit cl`) or a library `example`
applies it, or a GROUNDED list theorem does (a least fixed point); OPEN = not grounded, and a chain leaves the list (an
application inside a declaration the list does not name, inside a probe theorem with premises, or inside an OPEN one), so
this list cannot decide it; UNGROUNDED = neither.

LIMITS (printed beside the table):
  - Text, not elaborated terms: a local binder, a field or another namespace's declaration with the same name counts as a use;
    a use that never writes the name (a simp set, an instance, a notation) is not seen.
  - The population is the list's search directories only. The default list reads the layer projects (l1–l5); a list passed
    by --list names its own (row 675's compiler list lives in a Lean-arm directory, never in harness/).
  - The list is a snapshot of the headlines; a headline not on it is not counted.
  - A declaration's extent is read by layout (the next column-0 line ends it), not by the parser.
  - MACROS (row 690): a use inside a one-token `macro "tok" …` body is credited to every declaration whose code invokes tok
    (a word match; a macro invoked inside a macro is followed). `macro_rules`, `syntax`, `elab` and `notation` bodies are
    not followed, and an ordinary identifier spelled like a token reads as an invocation.
  - GROUND: a probe application grounds only from a CLOSED declaration (no binder before its type but `(k : Nat)` index
    groups); the closedness is read from text, and an auto-bound implicit is a binder the text does not show (Lean's
    `autoImplicit` defaults on; the report MEASURES, at its sha, the lakefiles and their lines naming it and the .lean files
    that set it false themselves, on its AUTOIMPLICIT line: row 793, where row 789 had typed "eleven" lakefiles and kent
    counted 15 at 52d31ba, with 0 lines and 9 s3/ files; since row 794 the line draws the default's conclusion only when 0
    lakefile lines name it, and its arms read the printed text; since row 795 an arm reads the boundary at ONE line, an arm
    runs main() itself on the fixture repo (`--repo`), and the fixture's second lakefile is a lakefile.lean; since row 796 the
    fixture has an EARLIER commit whose census and table differ from HEAD's, and arms run main() at that sha, so a read at
    HEAD where the sha was asked is seen; an empty or missing option value is refused; since row 886 so is an option name
    given as the value, and two probes' build logs differ between the commits, so a log found or read at HEAD where the sha
    was asked moves a printed ground verdict). Since row 693 the BUILD LOG is read too: the application grounds only if
    the probe's code writes no `sorry` and a committed log of that exact blob (logged-build.sh's header file= and file_sha256=)
    reads `saltbuild EXIT=0` and prints no sorryAx; otherwise it, and any chain reaching it, is GROUNDED-UNLOGGED, reported
    apart. A log written by another wrapper (no such header) is not read.
    An application inside a probe theorem with premises goes to OPEN. A file that declares its own same-named copy is SKIPPED and
    listed with its count of qualified mentions (which could be of the original); a same-named binder, or a qualified mention
    of another namespace's declaration in a file that declares no copy, is still read as the list's.
  - GROUNDED-CLOSED (row 781): a list theorem in a library file that is itself CLOSED is its own witness: no premise is
    WRITTEN in its statement, so no written premise can be unsatisfiable. Definitions are NOT unfolded: a statement that
    names a Prop (`CorrectStmt₅`, `SafetyStmt`) or a triple can hide a premise inside that definition, which this reading
    does not see; the probe rule above has the same limit (under it, a closed `example : SafetyStmt := safety` grounds
    `safety`). So the report prints each root's written statement beside its verdict, for the reader to judge which kind
    it is. A root grounds what it applies, as an `example` does, and the label names the ROOTS
    only (a closed theorem that a grounded list theorem, a probe or an example applies reads GROUNDED). Closed means: no
    binder before its type but index groups (the probe reading above); a statement (the text from its colon to the first `:=` at bracket depth
    0) that writes no `∀`, `Π`, `forall`, `→` or `->` (a premise in the type) and no `let` or `have` (which end that text
    early); no `variable` command above it in its file (a section variable is a binder the header does not show, whether or
    not Lean includes it); no `sorry` or `admit` in its own block. A closed theorem with a `∀` in its statement is not
    credited and reads by its applications, as before row 781. The library is trusted to build, as for an `example`; a
    closed list theorem pinned in a probe file is not credited (a probe grounds only through its log). A closed declaration
    NOT on the list does not ground what it applies (the chain leaves the list: OPEN).
"""
import hashlib
import io
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
IDC = r"[\w'!?]"   # Python's \w includes unicode letters and digits, so subscripts ₀-₉ count as identifier characters


def git(repo, *args):
    return subprocess.run(['git', '-C', repo, *args], capture_output=True, check=True).stdout.decode('utf-8', 'replace')


def strip_comments(src):
    """Lean source with `--` line comments, nested `/- … -/` block comments (docstrings included) and string literals blanked,
    line structure kept (newlines survive), so line numbers still match."""
    out = io.StringIO()
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        if depth:
            if src.startswith('/-', i):
                depth += 1; out.write('  '); i += 2
            elif src.startswith('-/', i):
                depth -= 1; out.write('  '); i += 2
            else:
                out.write('\n' if c == '\n' else ' '); i += 1
        elif src.startswith('/-', i):
            depth = 1; out.write('  '); i += 2
        elif src.startswith('--', i):
            while i < n and src[i] != '\n':
                out.write(' '); i += 1
        elif c == '"':
            out.write(' '); i += 1
            while i < n and src[i] != '"':
                if src[i] == '\\':
                    out.write(' '); i += 1
                out.write('\n' if i < n and src[i] == '\n' else ' '); i += 1
            if i < n:
                out.write(' '); i += 1
        else:
            out.write(c); i += 1
    return out.getvalue()


AUDIT = re.compile(r'^\s*#[A-Za-z_]+')   # every `#`-command (#print, #check, #closure, …) reads, never applies
TOP = re.compile(r'^(theorem|lemma|def|abbrev|instance|structure|inductive|class|example|noncomputable|private|protected|'
                 r'@\[|/-|--|#|end\b|namespace|section|open|set_option|variable|mutual|macro|syntax|attribute)')


def own_block(raw, dline):
    """The headline's own declaration: its pinned line through the line before the next top-level line (column 0). A use
    inside it (a recursive call) is not an application."""
    end = dline
    while end < len(raw) and not TOP.match(raw[end]):
        end += 1
    return set(range(dline, end + 1))


DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|example|structure|inductive|opaque)\b\s*([^\s:({\[]*)')


def declares(text, name):
    """True if this file declares its own `name` (any declaration kind, any namespace prefix). An unqualified mention there
    resolves to that copy inside its namespace (innermost first: row 675 met l4's own `inductive R4` beside L3's theorem R4,
    20 mentions, all of the copy). A QUALIFIED mention (`X.name`) could still be of the original: measure() counts those in
    the skipped files and the report prints the count beside the skip, so a hidden use cannot be silent."""
    return any((m := DECL.match(ln)) and m.group(2).split('.')[-1] == name for ln in text.split('\n'))


MACRO = re.compile(r'^macro\s+"([^"]+)"')   # row 690: a one-token tactic macro; its body's uses are its invokers'


def encloser(raw, k):
    """The short name of the declaration whose block holds line k (the nearest column-0 declaration line at or above it);
    '<example>' for an `example`; '' for an unnamed instance or no declaration; '<macro:tok>' for a `macro "tok"` body."""
    for j in range(k - 1, -1, -1):
        mm = MACRO.match(raw[j])
        if mm:
            return '<macro:' + mm.group(1) + '>'
        m = DECL.match(raw[j])
        if m:
            return '<example>' if m.group(1) == 'example' else m.group(2).split('.')[-1]
    return ''


CLOSE = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}


def closed_decl(raw, j):
    """True if the declaration at raw[j] (0-based) binds nothing before its type but index groups `(k : Nat)` / `{k : Nat}`:
    a closed instance, or one closed at every index (the shapes row 675 read in the compiler arm's witnesses: a `def` with no
    binder, a `theorem` over one iteration count). Any other binder (a hypothesis, a state, an instance) makes it a theorem
    with premises, not a witness."""
    m = DECL.match(raw[j])
    s = ' '.join(raw[j:j + 12])[m.end():]
    i = 0
    while True:
        while i < len(s) and s[i].isspace():
            i += 1
        if i >= len(s) or s[i] not in CLOSE:
            return True
        depth, k = 0, i
        while k < len(s):
            if s[k] in CLOSE:
                depth += 1
            elif s[k] in CLOSE.values():
                depth -= 1
                if depth == 0:
                    break
            k += 1
        grp = s[i + 1:k]
        if ':' not in grp or grp.split(':', 1)[1].strip() != 'Nat':
            return False
        i = k + 1


PREMISE = re.compile(r'∀|Π|→|->|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')
VARIABLE = re.compile(r'^\s*variable(?!' + IDC + r')')
SORRY = re.compile(r'(?<!' + IDC + r')(?:sorry|admit)(?!' + IDC + r')')


def own_statement(code, j):
    """The statement of the declaration at code[j] (comment-stripped lines, 0-based), after its binder groups: the text from
    the first colon at bracket depth 0 to the first `:=` at depth 0; None if there is no such pair within 40 lines (an
    equation-compiler definition, a `where` structure) or no declaration header at code[j] (row 781)."""
    m = DECL.match(code[j])
    if not m:
        return None
    s, depth, start = '\n'.join(code[j:j + 40])[m.end():], 0, None
    for i, c in enumerate(s):
        if c in '([{⦃⟨':
            depth += 1
        elif c in ')]}⦄⟩':
            depth -= 1
        elif depth == 0 and c == ':':
            if s.startswith(':=', i):
                return s[start:i] if start is not None else None
            if start is None:
                start = i + 1
    return None


def self_closed(raw, code, dline):
    """True if the list theorem pinned at raw[dline - 1] is CLOSED, so its own witness (row 781; the conditions are the
    module docstring's GROUNDED-CLOSED limit, one per line)."""
    stmt = own_statement(code, dline - 1)
    return (stmt is not None and closed_decl(raw, dline - 1)
            and not PREMISE.search(stmt)
            and not any(VARIABLE.match(c) for c in code[:dline - 1])
            and not any(SORRY.search(code[k - 1]) for k in own_block(raw, dline)))


def autoimplicit_census(repo, sha):
    """row 793 (kent's NOTES 1-2 on #126): (lakefiles at the sha, lines in them naming autoImplicit, .lean files with their
    own `set_option autoImplicit false` line), MEASURED, so the GROUNDED-CLOSED limit's premise is read at the tree, not typed."""
    files = git(repo, 'ls-tree', '-r', '--name-only', sha).splitlines()
    lake = [f for f in files if f.rsplit('/', 1)[-1].startswith('lakefile')]
    lines = sum(1 for f in lake for ln in git(repo, 'show', f'{sha}:{f}').split('\n') if 'autoImplicit' in ln)
    r = subprocess.run(['git', '-C', repo, 'grep', '-l', '-E', r'^[[:space:]]*set_option[[:space:]]+autoImplicit[[:space:]]+false',
                        sha, '--', '*.lean'], capture_output=True)   # rc 1 is "no match": counted as 0, never raised
    if r.returncode not in (0, 1):
        raise ValueError(f'git grep rc {r.returncode}: {r.stderr.decode("utf-8", "replace")[:200]}')
    return len(lake), lines, len([ln for ln in r.stdout.decode('utf-8', 'replace').splitlines() if ln.strip()])


def autoimplicit_line(sha, nl, nln, noff):
    """row 794 (kent's NOTE 2 on #127): the AUTOIMPLICIT line. Its conclusion is drawn only when the figures support it: Lean's
    default (on) holds in every file that does not set it only if NO lakefile line names autoImplicit; otherwise the line says
    no conclusion is drawn. With nln = 0 the text is row 793's, byte for byte."""
    if nln == 0:
        why = ("so Lean's default, on, holds in every file that does not set it, and GROUNDED-CLOSED's text reading cannot see "
               "an auto-bound implicit there")
    else:
        why = ("a lakefile may set it for a whole library, so no conclusion is drawn here: read those lines before "
               "trusting GROUNDED-CLOSED")
    return (f'AUTOIMPLICIT at {sha}: {nl} lakefiles, {nln} lines in them naming autoImplicit ({why}); '
            f'{noff} .lean files set `autoImplicit false` themselves (the safe direction for that reading). Row 793.')


def count_file(text, name, skip_line=None, hits=None):
    """(m1, m2) for one file's text: m1 lines of comment-stripped code using `name`; m2 raw occurrences. If `hits` is a list,
    (enclosing declaration's short name, closed?) is appended for each m1 line (for the grounding verdict)."""
    tok = re.compile(r'(?<!' + IDC + r')' + re.escape(name) + r'(?!' + IDC + r')')
    raw = text.split('\n')
    code = strip_comments(text).split('\n')
    skip = own_block(raw, skip_line) if skip_line else set()
    m1 = m2 = 0
    for k, (r, c) in enumerate(zip(raw, code), start=1):
        if k in skip or AUDIT.match(r):
            continue
        if tok.search(c):
            m1 += 1
            if hits is not None:
                j = next((j for j in range(k - 1, -1, -1) if DECL.match(raw[j])), None)
                hits.append((encloser(raw, k), j is not None and closed_decl(raw, j)))
        m2 += len(tok.findall(r))
    return m1, m2


def kind(path):
    base = path.rsplit('/', 1)[-1]
    # a red control (Mut*) or its unmutated control twin (Ctl*) filed under probes/ is no witness (the compiler arm's naming)
    ctl = '/probes/' in path and base.startswith(('Mut', 'Ctl'))
    red = '/mutants/' in path or '/attempts/' in path
    return 'red' if red or ctl else 'wit' if '/probes/' in path else 'lib'


def read_list(path):
    rows = []
    for ln in open(path, encoding='utf-8').read().splitlines():
        if not ln.strip() or ln.startswith('#') or ln.startswith('layer\t'):
            continue
        cols = ln.split('\t')
        if len(cols) not in (4, 5):
            raise ValueError(f'list row with {len(cols)} columns (4, or 5 with a source column): {ln!r}')
        layer, name, decl, search = cols[:4]
        dpath, dline = decl.rsplit(':', 1)
        rows.append((layer, name, dpath, int(dline), search.split()))
    return rows


def measure(repo, sha, rows, shown=None):   # sha: the verified commit every git call reads; shown: the name a message prints
    """{(layer, name): {'lib': [m1, m2], 'wit': [...], 'red': [...]}}, or raises ValueError on an unreadable pin."""
    files = [f for f in git(repo, 'ls-tree', '-r', '--name-only', sha).splitlines() if f.endswith('.lean')]
    cache = {}

    def blob(f):
        if f not in cache:
            cache[f] = git(repo, 'show', f'{sha}:{f}')
        return cache[f]
    loggrep = {}

    def logged(f):
        """row 693: True if probe f's code writes no `sorry` and a COMMITTED build log of THIS blob of f (logged-build.sh's
        header line: file=<path in its project> file_sha256=<sha256/16>) reads `saltbuild EXIT=0` and prints no sorryAx. The
        logs are found by `git grep -F` of that header fragment at the sha, then read whole; only the header line counts."""
        if re.search(r'(?<!' + IDC + r')sorry(?!' + IDC + r')', strip_comments(blob(f))):
            return False
        p, rel = f.split('/', 1)
        h = hashlib.sha256(blob(f).encode('utf-8')).hexdigest()[:16]
        key = (p, rel, h)
        if key not in loggrep:
            r = subprocess.run(['git', '-C', repo, 'grep', '-l', '-F', f'file={rel} file_sha256={h}', sha, '--', f'{p}/logs/'],
                               capture_output=True)
            ok = False
            for ln in r.stdout.decode('utf-8', 'replace').splitlines():
                t = git(repo, 'show', f'{sha}:{ln.split(":", 1)[1]}')
                if not re.search(r'(?:^|\s)file=' + re.escape(rel) + r' file_sha256=' + h + r'(?:\s|$)', t.split('\n', 1)[0]):
                    continue
                ex = re.findall(r'(?m)^saltbuild EXIT=(\d+)', t)
                if ex[-1:] == ['0'] and not any('sorryAx' in a for a in t.split('\n') if 'depends on axioms' in a):
                    ok = True
                    break
            loggrep[key] = ok
        return loggrep[key]
    musers = {}

    def macro_users(tok, search, seen=frozenset()):
        """[(encloser, closed?, kind)] for every code line in the search population that invokes macro `tok` (a word match on
        comment- and string-stripped code, so the macro's own `macro "tok"` line never matches); a user that is itself a macro
        body is resolved in turn, and `seen` stops a cycle (row 690)."""
        key = (tok, tuple(search))
        if tok in seen:
            return []
        if key not in musers:
            tw = re.compile(r'(?<!' + IDC + r')' + re.escape(tok) + r'(?!' + IDC + r')')
            out = []
            for f in files:
                if f.split('/', 1)[0] not in search or '/.lake/' in f or f.startswith('.lake'):
                    continue
                raw = blob(f).split('\n')
                for k, (r, c) in enumerate(zip(raw, strip_comments(blob(f)).split('\n')), start=1):
                    if AUDIT.match(r) or not tw.search(c):
                        continue
                    e = encloser(raw, k)
                    if e.startswith('<macro:'):
                        out += macro_users(e[7:-1], search, seen | {tok})
                        continue
                    j = next((j for j in range(k - 1, -1, -1) if DECL.match(raw[j])), None)
                    out.append((e, j is not None and closed_decl(raw, j), kind(f), f))
            musers[key] = out
        return musers[key]
    res = {}
    for layer, name, dpath, dline, search in rows:
        lines = blob(dpath).split('\n') if dpath in files else []
        if not (0 < dline <= len(lines)) or not re.search(r'\b(theorem|lemma)\s+(?:' + IDC + r'+\.)*' + re.escape(name)
                                                           + r'(?!' + IDC + r')', lines[dline - 1]):
            raise ValueError(f'UNREADABLE: {layer} {name}: {dpath}:{dline} is not its declaration at {sha if shown is None else shown}')
        acc = {'lib': [0, 0], 'wit': [0, 0], 'red': [0, 0], 'by': set(), 'copies': [], 'wclosed': 0, 'wlogged': 0,
               'selfclosed': kind(dpath) == 'lib' and self_closed(lines, strip_comments(blob(dpath)).split('\n'), dline)}
        acc['stmt'] = ' '.join((own_statement(strip_comments(blob(dpath)).split('\n'), dline - 1) or '').split())
        for f in files:
            if f.split('/', 1)[0] not in search or '/.lake/' in f or f.startswith('.lake'):
                continue
            if f != dpath and declares(blob(f), name):
                q = len(re.findall(r'(?<=\.)' + re.escape(name) + r'(?!' + IDC + r')', strip_comments(blob(f))))
                acc['copies'].append(f'{f} (qualified mentions {q})')
                continue
            hits = []
            m1, m2 = count_file(blob(f), name, dline if f == dpath else None, hits)
            for e0, closed0 in hits:
                users = macro_users(e0[7:-1], search) if e0.startswith('<macro:') else [(e0, closed0, kind(f), f)]
                for e, closed, kd, uf in users:
                    if kd == 'lib':
                        acc['by'].add(e)
                    elif kd == 'wit' and closed:
                        acc['wclosed'] += 1
                        acc['wlogged'] += 1 if logged(uf) else 0
                    elif kd == 'wit':
                        acc['by'].add('<probe>' + e)   # inside a probe theorem with premises: a chain through an unlisted one
            acc[kind(f)][0] += m1
            acc[kind(f)][1] += m2
        res[(layer, name)] = acc
    return res


GROUNDS = ('GROUNDED', 'GROUNDED-CLOSED')


def ground(rows, res):
    """GROUNDED: a probe applies it, or a library `example` does, or a GROUNDED or GROUNDED-CLOSED theorem of the list
    applies it in its own block (a least fixed point). GROUNDED-CLOSED (row 781): nothing above grounds it, and it is itself
    a closed library theorem, its own witness. OPEN: not grounded, and some library application sits in a declaration NOT on
    the list, so this list cannot decide it. UNGROUNDED: every library application sits in a list theorem that is itself not
    grounded, or there is none: no chain of applications reaches a closed instance."""
    names = {n for _, n, *_ in rows}
    st = {(l, n): 'GROUNDED' if res[(l, n)].get('wlogged', 0) or '<example>' in res[(l, n)]['by']
          else 'GROUNDED-CLOSED' if res[(l, n)].get('selfclosed')
          else 'UNGROUNDED' for l, n, *_ in rows}
    byname = {}
    for (l, n) in st:
        byname.setdefault(n, []).append((l, n))

    def fix(state, rule):
        changed = True
        while changed:
            changed = False
            for l, n, *_ in rows:
                if st[(l, n)] == 'UNGROUNDED' and any(rule(e) for e in res[(l, n)]['by']):
                    st[(l, n)] = state
                    changed = True
    fix('GROUNDED', lambda e: e in names and any(st[k] in GROUNDS for k in byname[e]))
    # row 781: a closed theorem that a grounded list theorem also applies reads GROUNDED; GROUNDED-CLOSED names the roots only
    # (one pass: the move keeps the state in GROUNDS, so no other row's reading changes)
    for l, n, *_ in rows:
        if st[(l, n)] == 'GROUNDED-CLOSED' and any(e in names and any(st[k] in GROUNDS for k in byname[e])
                                                   for e in res[(l, n)]['by']):
            st[(l, n)] = 'GROUNDED'
    # row 693: a closed probe application with no clean committed log of its exact blob grounds only as GROUNDED-UNLOGGED,
    # and so does a chain that reaches one; never as GROUNDED
    for l, n, *_ in rows:
        if st[(l, n)] == 'UNGROUNDED' and res[(l, n)]['wclosed']:
            st[(l, n)] = 'GROUNDED-UNLOGGED'
    fix('GROUNDED-UNLOGGED', lambda e: e in names and any(st[k] in ('GROUNDED', 'GROUNDED-UNLOGGED') for k in byname[e]))
    # what is left is not grounded by the list; a chain that leaves the list (or passes through an OPEN one) is undecided
    fix('OPEN', lambda e: e not in names or any(st[k] == 'OPEN' for k in byname[e]))
    return st


def report(sha, rows, res):
    gr = ground(rows, res)
    print(f'headline_apps at {sha}: {len(rows)} headlines (m1 = code lines using the name; m2 = raw occurrences)')
    print('layer\tname\tlib m1\tlib m2\twit m1\twit cl\tred m1\tground')
    for layer, name, *_ in rows:
        a = res[(layer, name)]
        print(f"{layer}\t{name}\t{a['lib'][0]}\t{a['lib'][1]}\t{a['wit'][0]}\t{a['wclosed']}\t{a['red'][0]}\t{gr[(layer, name)]}")
    nolib = [f'{l}.{n}' for l, n, *_ in rows if res[(l, n)]['lib'][0] == 0]
    none_ = [f'{l}.{n}' for l, n, *_ in rows if res[(l, n)]['lib'][0] == 0 and res[(l, n)]['wit'][0] == 0]
    comment_only = [f'{l}.{n}' for l, n, *_ in rows if res[(l, n)]['lib'][0] == 0 < res[(l, n)]['lib'][1]]
    print(f'VERDICT: no library application: {len(nolib)} {nolib}')
    print(f'VERDICT: no application at all (library or probes): {len(none_)} {none_}')
    print(f'VERDICT: named only in library comments or docstrings: {len(comment_only)} {comment_only}')
    ung = [f'{l}.{n}' for l, n, *_ in rows if gr[(l, n)] == 'UNGROUNDED']
    opn = [f'{l}.{n}' for l, n, *_ in rows if gr[(l, n)] == 'OPEN']
    unl = [f'{l}.{n}' for l, n, *_ in rows if gr[(l, n)] == 'GROUNDED-UNLOGGED']
    print(f'VERDICT: UNGROUNDED (no chain of applications, through this list, reaches a probe or an example): {len(ung)} {ung}')
    print(f'VERDICT: GROUNDED-UNLOGGED (a closed probe application, or a chain to one, but no committed log of that probe blob '
          f'reads EXIT=0 without sorryAx, or its code writes sorry): {len(unl)} {unl}')
    print(f'VERDICT: OPEN (a chain leaves this list, so the list cannot decide it): {len(opn)} {opn}')
    gcl = [f'{l}.{n}' for l, n, *_ in rows if gr[(l, n)] == 'GROUNDED-CLOSED']
    print(f'VERDICT: GROUNDED-CLOSED (nothing else grounds it; a closed library theorem, its own witness: row 781; closed '
          f'means its WRITTEN statement has no premise, a named Prop is not unfolded, row 789): {len(gcl)} {gcl}')
    for l, n, *_ in rows:   # the limit rides with the verdict: the WRITTEN statement, definitions not unfolded
        if gr[(l, n)] == 'GROUNDED-CLOSED':
            s = res[(l, n)].get('stmt', '')
            print(f'  ROOT {l}.{n}, its written statement (a named Prop is not unfolded): {s[:240]}{" …" if len(s) > 240 else ""}')
    cps = {f'{l}.{n}': res[(l, n)]['copies'] for l, n, *_ in rows if res[(l, n)]['copies']}
    print(f'SKIPPED (a file that declares its own same-named copy; its unqualified mentions are of the copy; a qualified '
          f'mention X.name, counted per file, could be of the original and is read by hand): {len(cps)} {cps}')
    print('LIMITS: text, not elaborated terms (a same-named binder counts; a name never written is not seen); the population '
          'is the search directories only; the list is a snapshot; a `macro "tok"` body counts for tok\'s invokers, '
          '`macro_rules`, `syntax`, `elab` and `notation` bodies are not followed, and an ordinary identifier spelled like a '
          'macro token reads as an invocation (row 690; the second clause can over-credit, row 951); closedness is read from text (a list theorem with a `∀`, `→`, `let` or '
          '`have` in its statement, or a `variable` above it, is not credited as closed; an auto-bound implicit is not seen; '
          'a named Prop in a statement is not unfolded, for a probe as for a root; row 781).')


def list_rows_ok(d):
    p4, p5, p6 = f'{d}/l4.tsv', f'{d}/l5.tsv', f'{d}/l6.tsv'
    for p, s in ((p4, 'LX\tfoo\tlx/VIRLX/A.lean:1\tlx\n'), (p5, 'LX\tfoo\tlx/VIRLX/A.lean:1\tlx\tsrc-a\n'),
                 (p6, 'LX\tfoo\tlx/VIRLX/A.lean:1\tlx\tsrc-a\textra\n')):
        with open(p, 'w', encoding='utf-8') as f:
            f.write(s)
    try:
        read_list(p6)
        return False
    except ValueError:
        pass
    try:
        return read_list(p4) == read_list(p5) == [('LX', 'foo', 'lx/VIRLX/A.lean', 1, ['lx'])]
    except ValueError:
        return False


def selftest():
    # kent's LOW 2 on #148 (row 951): a run's temp dirs (the fixture repo, A66's no-repo dir) live under ONE parent, removed at
    # every exit; before this the selftest removed none (2,682 selftest dirs and 572 no-repo dirs at that read)
    top = tempfile.mkdtemp(prefix='headline-apps-selftest-')
    try:
        return selftest_in(top)
    finally:
        shutil.rmtree(top, ignore_errors=True)   # HA-SELFTEST-CLEANUP


def selftest_in(top):
    print('== selftest (each arm is a plant the instrument must SEE)')
    d = os.path.join(top, 'fx')
    os.makedirs(d)
    os.makedirs(f'{d}/lx/VIRLX'); os.makedirs(f'{d}/lx/probes'); os.makedirs(f'{d}/lx/mutants'); os.makedirs(f'{d}/lx/attempts')
    os.makedirs(f'{d}/lx/sub')   # row 794: a second lakefile, so the census's three figures are distinct
    files = {
        # every list row's own declaration carries a hypothesis binder `(h : 1 = 1)`: a premised theorem, which only an
        # application can ground (row 781: a CLOSED library theorem is its own witness; arms A26-A30 plant that shape)
        'lx/VIRLX/A.lean': ('theorem foo (h : 1 = 1) : True := trivial\n'          # 1  the declaration (excluded)
                            'theorem zap (h : 1 = 1) : True := trivial\n'           # 2  declared, never used
                            'theorem qux (h : 1 = 1) : True := trivial\n'           # 3  declared, named only in comments
                            '-- foo and qux in a line comment\n'        # 4
                            '/- foo in a block /- nested foo -/ still -/\n'  # 5
                            '/-- doc: foo -/\n'                          # 6
                            'theorem bar : True := foo\n'               # 7  ONE code use
                            'theorem baz : True := X.foo\n'             # 8  a qualified use counts
                            'theorem foo₁ : True := trivial\n'          # 9  a longer identifier: not foo
                            'def foo_bar := "foo in a string"\n'        # 10 not foo (identifier and string)
                            '#print axioms foo\n'                        # 11 audit (excluded)
                            '#closure foo\n'                             # 12 any #-command (excluded)
                            'theorem rec (h : 1 = 1) : True := by\n'     # 13 rec's declaration
                            '  exact rec\n'                              # 14 its recursive call: inside its own block
                            'theorem after : True := rec\n'              # 15 ONE application of rec
                            'theorem att (h : 1 = 1) : True := trivial\n'   # 16 applied only in an attempts file
                            'theorem mx (h : 1 = 1) : True := trivial\n'    # 17 applied only by a Mut*/Ctl* control in probes/
                            'theorem cp (h : 1 = 1) : True := trivial\n'    # 18 a probe declares its OWN cp and applies that
                            'theorem hx (h : 1 = 1) : True := trivial\n'    # 19 applied only inside a probe theorem WITH a hypothesis
                            'theorem nx (h : 1 = 1) : True := trivial\n'),  # 20 applied inside a probe theorem over (k : Nat) only
        'lx/probes/W.lean': 'example : True := foo\n',
        'lx/mutants/R.lean': 'example : True := foo\n',
        'lx/attempts/T.lean': 'example : True := att\n',               # a red control the library does not build
        'lx/VIRLX/B.lean': ('theorem inner (h : 1 = 1) : True := trivial\n'     # 1  applied by mid only
                            'theorem mid (h : 1 = 1) : True := inner\n'         # 2  applied by top only
                            'theorem top (h : 1 = 1) : True := mid\n'           # 3  applied by nothing: the chain ends here
                            'theorem g_inner (h : 1 = 1) : True := trivial\n'   # 4  applied by g_mid
                            'theorem g_mid (h : 1 = 1) : True := g_inner\n'     # 5  applied by a probe
                            'theorem o_inner (h : 1 = 1) : True := o_low\n'     # 6  applied by helper, which is NOT on the list
                            'theorem helper : True := o_inner\n'        # 7  CLOSED, but not on the list: still OPEN (row 781)
                            'theorem o_low (h : 1 = 1) : True := trivial\n'),   # 8  applied only by o_inner (OPEN)
        'lx/probes/W2.lean': 'example : True := g_mid\n',
        'lx/probes/MutX.lean': 'example : True := mx\n',              # a red control filed in probes/ (Mut*)
        'lx/probes/CtlX.lean': 'example : True := mx\n',              # its unmutated control twin (Ctl*)
        'lx/probes/CopyCp.lean': 'theorem cp : True := trivial\nexample : True := cp\n',   # a same-named copy, used
        'lx/probes/Hyp.lean': 'theorem hv {n : Nat}\n    (h : n = n + 1) : True := hx\n',   # not closed: a hypothesis binder
        'lx/probes/Idx.lean': 'theorem iv (k : Nat) : True := nx\n',                     # closed but for an index
        'lx/VIRLX/C.lean': 'theorem NS.pre (h : 1 = 1) : True := trivial\ntheorem usepre : True := NS.pre\n',  # row 682
        'lx/VIRLX/D.lean': ('theorem mrule (h : 1 = 1) : True := trivial\n'        # 1  applied only inside a macro body
                            'macro "usem" : tactic => `(tactic| exact mrule)\n'    # 2  the macro (its token is a string)
                            'theorem viam (h : 1 = 1) : True := by usem\n'),       # 3  invokes the macro: applies mrule
        'lx/probes/W3.lean': 'example : True := viam\n',                         # grounds viam (row 690)
        'lx/VIRLX/E.lean': ('theorem sx (h : 1 = 1) : True := trivial\n'   # 1  its probe's only log prints sorryAx (row 693)
                            'theorem ux (h : 1 = 1) : True := trivial\n'   # 2  its probe has no log
                            'theorem tx (h : 1 = 1) : True := trivial\n'   # 3  its probe's log is of another blob (stale)
                            'theorem vx (h : 1 = 1) : True := trivial\n'), # 4  its probe writes `sorry` (log clean)
        'lx/probes/S1.lean': 'example : True := sx\n',
        'lx/probes/S2.lean': 'example : True := ux\n',
        'lx/probes/S3.lean': 'example : True := tx\n',
        'lx/probes/S4.lean': 'theorem w4 : True := by sorry\nexample : True := vx\n',
        'lx/VIRLX/F.lean': ('theorem cl : True := And.left ⟨pr rfl, cc⟩\n'   # 1  CLOSED: its own witness; applies pr, cc
                            'theorem pr (h : 1 = 1) : True := trivial\n'     # 2  premised, applied only by cl (row 781)
                            'theorem op (h : 1 = 1) : True := trivial\n'     # 3  cl's premised twin, applied by nothing
                            'theorem pt : 1 = 1 → True := fun _ => trivial\n'   # 4  no binder, a premise in its TYPE
                            'theorem ps : True := by sorry\n'                # 5  no binder, its proof writes sorry
                            'theorem cc : True := trivial\n'),               # 6  CLOSED, and applied by cl: not a root

        'lx/VIRLX/G.lean': 'variable (hv : 1 = 1)\ninclude hv\ntheorem pv : True := trivial\n',   # a section variable
        'lx/probes/P.lean': 'theorem pp : True := trivial\n',                # a closed list theorem pinned in a probe
        # row 789 (kent's NOTE 1 on #125): one plant per premise marker, so each marker has an arm that a mutant can red
        'lx/VIRLX/H.lean': ('theorem pa : ∀ n : Nat, n = n := fun _ => rfl\n'           # 1  ∀
                            'theorem pb : (Π n : Nat, n = n) := fun _ => rfl\n'         # 2  Π
                            'theorem pc : 1 = 1 -> True := fun _ => trivial\n'          # 3  ->
                            'theorem pd : forall n : Nat, n = n := fun _ => rfl\n'      # 4  forall
                            'theorem pe : let k := 1; k = k := rfl\n'                   # 5  let (ends the statement early)
                            'theorem pf : have k : 1 = 1 := rfl; True := trivial\n'     # 6  have
                            'theorem pg : True := by admit\n'                           # 7  admit in its block
                            'theorem ph : True ∧\n'                                     # 8  → on the statement's 2nd line
                            '    (1 = 1 → True) := ⟨trivial, fun _ => trivial⟩\n'      # 9
                            'theorem pk : True ∧\n'                                     # 10 a premise-free statement, 2 lines
                            '    True := ⟨trivial, trivial⟩\n'                          # 11
                            'theorem pj : Outlet.forallOk = Outlet.forallOk := rfl\n'   # 12 forall, let INSIDE identifiers
                            # row 793 (kent's NOTE 3 on #126): sorry/admit inside identifiers, and a statement over THREE lines
                            'theorem pl : True := nosorry.readmit\n'                    # 13 sorry, admit END an identifier
                            'theorem pm : True := sorryFree.admitOk\n'                  # 14 sorry, admit BEGIN one
                            'theorem pn : True ∧\n'                                     # 15 a premise-free statement, 3 lines
                            '    True ∧\n'                                              # 16
                            '    True := ⟨trivial, trivial, trivial⟩\n'                 # 17
                            'theorem po : True ∧\n'                                     # 18 → on the statement's THIRD line
                            '    True ∧\n'                                              # 19
                            '    (1 = 1 → True) := ⟨trivial, trivial, fun _ => trivial⟩\n'),  # 20
        'lx/lakefile.toml': 'name = "lx"\n# autoImplicit is named on this line only\n',   # row 793: the census's subject
        # row 794 (kent's NOTE 1 on #127): the census reads (2, 3, 1), three DISTINCT figures, so a swap or a duplicated
        # figure reds A49; I.lean sets it false on TWO lines, so a count of lines (not files) reds it too
        # row 795 (kent's NOTE 3 on #128): the second lakefile is a lakefile.LEAN, so a census reading .toml only reds A49
        'lx/sub/lakefile.lean': 'import Lake\n-- autoImplicit named here\n-- and autoImplicit again\n',
        'lx/VIRLX/I.lean': ('set_option autoImplicit false\ntheorem pz : True := trivial\n'
                            'set_option autoImplicit false in\ntheorem pz2 : True := trivial\n'),  # sets it false itself
        # row 794 (kent's NOTE 3 on #127): two statements of exactly the window's 40 lines, their `:=` on the 40th
        'lx/VIRLX/W.lean': ('theorem pw1 : True ∧\n' + '    True ∧\n' * 38 + '    (1 = 1 → True) := by trivial\n'   # 1-40
                            'theorem pw2 : True ∧\n' + '    True ∧\n' * 38 + '    True := by trivial\n'),           # 41-80
        'lx/VIRLX/G2.lean': 'section\n  variable (hv : 1 = 1)\n  include hv\ntheorem pv2 : True := trivial\nend\n',  # indented
        # row 886 (kent's NOTE 1 on #130): two probes whose build logs DIFFER between c1 and HEAD (the logs are written below)
        'lx/VIRLX/J.lean': ('theorem lgx (h : 1 = 1) : True := trivial\n'    # 1  its probe's only clean log is in c1 alone
                            'theorem lgy (h : 1 = 1) : True := trivial\n'),  # 2  its probe's log prints sorryAx at c1 only
        'lx/probes/LX1.lean': 'example : True := lgx\n',
        'lx/probes/LY1.lean': 'example : True := lgy\n',
    }
    # row 796 (kent's NOTE 1 on #129, UNSAFE: the sha binding was read by no arm): the fixture is TWO commits. The first, c1,
    # differs from HEAD in every figure the arms at --sha c1 read: a third lakefile (lx/old, deleted at HEAD) naming
    # autoImplicit once, I.lean setting nothing false yet, and a library file (Old.lean, deleted at HEAD) applying foo once
    # more. c1's census reads (3, 4, 0) where HEAD's reads (2, 3, 1); foo's lib m1 reads 3 at c1 and 2 at HEAD.
    old_only = {'lx/old/lakefile.toml': 'name = "old"\n# autoImplicit named once here\n',
                'lx/VIRLX/Old.lean': 'theorem oldfoo : True := foo rfl\n'}
    c1_over = {'lx/VIRLX/I.lean': '-- not yet: set_option autoImplicit false\ntheorem pz : True := trivial\n'}
    os.makedirs(f'{d}/lx/logs')
    os.makedirs(f'{d}/lx/old')
    for p, s in {**files, **c1_over, **old_only}.items():
        with open(f'{d}/{p}', 'w', encoding='utf-8') as f:
            f.write(s)
    # row 693: build logs, in logged-build.sh's header form, for the probes that must ground (a clean log of the exact blob),
    # and for S1 (sorryAx), S3 (a stale file_sha256) and S4 (clean, but its code writes sorry); S2 has none
    h16 = lambda p: hashlib.sha256(files[p].encode('utf-8')).hexdigest()[:16]
    logs = {'w': ('probes/W.lean', h16('lx/probes/W.lean'), '[propext]'),
            'w2': ('probes/W2.lean', h16('lx/probes/W2.lean'), '[propext]'),
            'idx': ('probes/Idx.lean', h16('lx/probes/Idx.lean'), '[propext]'),
            'w3': ('probes/W3.lean', h16('lx/probes/W3.lean'), '[propext]'),
            's1': ('probes/S1.lean', h16('lx/probes/S1.lean'), '[propext, sorryAx]'),
            's3': ('probes/S3.lean', '0000000000000000', '[propext]'),
            's4': ('probes/S4.lean', h16('lx/probes/S4.lean'), '[propext]')}
    def write_log(k, rel, h, ax):
        with open(f'{d}/lx/logs/{k}.log', 'w', encoding='utf-8') as f:
            f.write(f'logged-build: mode=audit project=lx root=x file={rel} file_sha256={h} imports=X\n'
                    f"'X.w' depends on axioms: {ax}\nsaltbuild EXIT=0\n")
    for k, (rel, h, ax) in logs.items():
        write_log(k, rel, h, ax)
    # row 886 (kent's NOTE 1 on #130): at c1, lx1.log is LX1's clean log and ly1.log prints sorryAx; at HEAD lx1.log is gone
    # and ly1.log is clean. So lgx reads GROUNDED at c1 and GROUNDED-UNLOGGED at HEAD, lgy the reverse: a log found (the
    # `git grep`) or read (the `git show`) at HEAD where the sha was asked moves a ground verdict
    write_log('lx1', 'probes/LX1.lean', h16('lx/probes/LX1.lean'), '[propext]')
    write_log('ly1', 'probes/LY1.lean', h16('lx/probes/LY1.lean'), '[propext, sorryAx]')
    git(d, 'init', '-q'); git(d, 'add', '.')
    git(d, '-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-q', '-m', 'c1')
    c1 = git(d, 'rev-parse', 'HEAD').strip()
    for p in c1_over:
        with open(f'{d}/{p}', 'w', encoding='utf-8') as f:
            f.write(files[p])
    for p in old_only:
        os.remove(f'{d}/{p}')
    os.remove(f'{d}/lx/logs/lx1.log')
    write_log('ly1', 'probes/LY1.lean', h16('lx/probes/LY1.lean'), '[propext]')
    git(d, 'add', '-A')
    git(d, '-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-q', '-m', 'fixture')
    rows = [('LX', 'foo', 'lx/VIRLX/A.lean', 1, ['lx']), ('LX', 'zap', 'lx/VIRLX/A.lean', 2, ['lx']),
            ('LX', 'qux', 'lx/VIRLX/A.lean', 3, ['lx']), ('LX', 'rec', 'lx/VIRLX/A.lean', 13, ['lx']),
            ('LX', 'att', 'lx/VIRLX/A.lean', 16, ['lx']), ('LX', 'mx', 'lx/VIRLX/A.lean', 17, ['lx']),
            ('LX', 'cp', 'lx/VIRLX/A.lean', 18, ['lx']), ('LX', 'hx', 'lx/VIRLX/A.lean', 19, ['lx']),
            ('LX', 'nx', 'lx/VIRLX/A.lean', 20, ['lx'])]
    chain = [('LX', n, 'lx/VIRLX/B.lean', k, ['lx']) for k, n in
             enumerate(['inner', 'mid', 'top', 'g_inner', 'g_mid', 'o_inner'], start=1)]
    chain.append(('LX', 'o_low', 'lx/VIRLX/B.lean', 8, ['lx']))
    res = measure(d, 'HEAD', rows)
    foo, zap, qux, rec = res[('LX', 'foo')], res[('LX', 'zap')], res[('LX', 'qux')], res[('LX', 'rec')]
    att, mx, cp = res[('LX', 'att')], res[('LX', 'mx')], res[('LX', 'cp')]
    gr = ground(chain, measure(d, 'HEAD', chain))
    arms = [
        ('A1 a never-used headline reads 0 on both axes', zap['lib'] == [0, 0] and zap['wit'] == [0, 0]),
        ('A2 comments, a nested block and a docstring are not code uses (lib m1 = 2: bar, baz)', foo['lib'][0] == 2),
        ('A3 the raw axis sees them (lib m2 = 7: line 4, two in line 5, 6, 7, 8, and the string in 10)', foo['lib'][1] == 7),
        ('A4 probes and mutants are counted apart', foo['wit'] == [1, 1] and foo['red'] == [1, 1]),
        ('A5 a comment-only name reads m1 0, m2 1', qux['lib'] == [0, 1]),
        ('A6 foo₁, foo_bar and a string are not foo', count_file('theorem foo₁ : True := x\ndef foo_bar := "foo"\n', 'foo')[0] == 0),
        ('A8 a recursive call inside its own declaration is not an application (rec reads 1: line 15 only)',
         rec['lib'] == [1, 1]),
        ('A9 a #closure line reads, never applies', count_file('#closure foo\n', 'foo') == (0, 0)),
        ('A10 a use only in an attempts/ file (a red control no library builds) is not a library application',
         att['lib'] == [0, 0] and att['red'] == [1, 1]),
        ('A11 a chain of library applications that ends at a theorem nothing applies is UNGROUNDED at every link '
         '(inner, mid, top), though inner and mid each read lib m1 = 1',
         [gr[('LX', n)] for n in ('inner', 'mid', 'top')] == ['UNGROUNDED'] * 3),
        ('A12 a probe that applies g_mid grounds g_mid AND, through it, g_inner', gr[('LX', 'g_mid')] == 'GROUNDED'
         and gr[('LX', 'g_inner')] == 'GROUNDED'),
        ('A13 an application inside a declaration NOT on the list leaves the chain undecided (OPEN), never grounded',
         gr[('LX', 'o_inner')] == 'OPEN'),
        ('A14 a theorem applied only inside an OPEN list theorem is OPEN too, never UNGROUNDED', gr[('LX', 'o_low')] == 'OPEN'),
        ('A15 a Mut*/Ctl* control filed under probes/ is not a witness (mx: wit 0, red 2)',
         mx['wit'] == [0, 0] and mx['red'] == [2, 2]),
        ('A16 a file that declares its own same-named cp is skipped and reported (its mentions are of its copy): wit 0, '
         'one copy, UNGROUNDED', cp['wit'] == [0, 0] and cp.get('copies') == ['lx/probes/CopyCp.lean (qualified mentions 0)']
         and ground([r for r in rows if r[1] == 'cp'], res)[('LX', 'cp')] == 'UNGROUNDED'),
        ('A17 a probe theorem with a hypothesis binder is no closed instance: hx reads wit 1 and OPEN, never GROUNDED',
         res[('LX', 'hx')]['wit'][0] == 1 and ground(rows, res)[('LX', 'hx')] == 'OPEN'),
        ('A18 a probe theorem whose only binder is an index (k : Nat) is closed for every k: nx GROUNDED',
         ground(rows, res)[('LX', 'nx')] == 'GROUNDED'),
        ('A19 a list row may carry a fifth column (its source) and reads as the four-column row; six columns are refused',
         list_rows_ok(d)),
    ]
    try:
        measure(d, 'HEAD', [('LX', 'foo', 'lx/VIRLX/A.lean', 7, ['lx'])])
        stale = False
    except ValueError:
        stale = True
    arms.append(('A7 a stale pin (line 7 is not foo\'s declaration) is UNREADABLE', stale))
    try:   # row 682: compiler/VIRC/S2.lean declares `theorem WN.det_stuck`; the pin check must read that header as det_stuck's
        pre = measure(d, 'HEAD', [('LX', 'pre', 'lx/VIRLX/C.lean', 1, ['lx'])])[('LX', 'pre')]
        pre_ok = pre['lib'] == [1, 1]
    except ValueError:
        pre_ok = False
    arms.append(('A20 a declaration header with a namespace prefix (`theorem NS.pre`) is pre\'s declaration; its one use '
                 'reads lib [1, 1]', pre_ok))
    mac = [('LX', 'mrule', 'lx/VIRLX/D.lean', 1, ['lx']), ('LX', 'viam', 'lx/VIRLX/D.lean', 3, ['lx'])]   # row 690
    arms.append(('A21 a theorem applied only inside a `macro "tok"` body is applied by each declaration that invokes tok: '
                 'mrule is GROUNDED through viam, which a probe applies', ground(mac, measure(d, 'HEAD', mac))[('LX', 'mrule')]
                 == 'GROUNDED'))
    logrows = [('LX', n, 'lx/VIRLX/E.lean', k, ['lx']) for k, n in enumerate(['sx', 'ux', 'tx', 'vx'], start=1)]   # row 693
    lg = ground(logrows, measure(d, 'HEAD', logrows))
    arms += [
        ('A22 a closed probe application whose only build log prints sorryAx is GROUNDED-UNLOGGED, never GROUNDED',
         lg[('LX', 'sx')] == 'GROUNDED-UNLOGGED'),
        ('A23 a closed probe application with no build log of its file is GROUNDED-UNLOGGED', lg[('LX', 'ux')] == 'GROUNDED-UNLOGGED'),
        ('A24 a log of ANOTHER blob of the probe (a stale file_sha256) does not ground it: GROUNDED-UNLOGGED',
         lg[('LX', 'tx')] == 'GROUNDED-UNLOGGED'),
        ('A25 a probe whose code writes `sorry` does not ground, even with a clean log: GROUNDED-UNLOGGED',
         lg[('LX', 'vx')] == 'GROUNDED-UNLOGGED'),
    ]
    clrows = [('LX', n, 'lx/VIRLX/F.lean', k, ['lx']) for k, n in enumerate(['cl', 'pr', 'op', 'pt', 'ps', 'cc'], start=1)]
    clrows += [('LX', 'pv', 'lx/VIRLX/G.lean', 3, ['lx']), ('LX', 'pp', 'lx/probes/P.lean', 1, ['lx'])]   # row 781
    cg = ground(clrows, measure(d, 'HEAD', clrows))
    arms += [
        ('A26 a CLOSED library theorem nothing applies is its own witness: cl GROUNDED-CLOSED, while its premised twin op '
         'reads UNGROUNDED', cg[('LX', 'cl')] == 'GROUNDED-CLOSED' and cg[('LX', 'op')] == 'UNGROUNDED'),
        ('A27 a closed library theorem grounds what it applies: pr GROUNDED', cg[('LX', 'pr')] == 'GROUNDED'),
        ('A28 a premise in the TYPE (`: 1 = 1 → True`, no binder) is no closed theorem: pt UNGROUNDED',
         cg[('LX', 'pt')] == 'UNGROUNDED'),
        ('A29 a closed theorem whose proof writes `sorry` is not its own witness: ps UNGROUNDED', cg[('LX', 'ps')] == 'UNGROUNDED'),
        ('A30 a `variable` above the declaration is a binder its header does not show: pv UNGROUNDED',
         cg[('LX', 'pv')] == 'UNGROUNDED'),
        ('A31 a closed list theorem pinned in a probe file is not credited (a probe grounds only through its log): pp '
         'UNGROUNDED', cg[('LX', 'pp')] == 'UNGROUNDED'),
        ('A32 a closed theorem that a grounded list theorem applies reads GROUNDED (GROUNDED-CLOSED names the roots only): '
         'cc GROUNDED', cg[('LX', 'cc')] == 'GROUNDED'),
    ]
    rc = measure(d, 'HEAD', clrows)
    arms.append(('A33 the report carries each root\'s WRITTEN statement (colon to `:=`): cl reads `True`, pt reads '
                 '`1 = 1 → True`', rc[('LX', 'cl')]['stmt'] == 'True' and rc[('LX', 'pt')]['stmt'] == '1 = 1 → True'))
    hrows = [('LX', n, 'lx/VIRLX/H.lean', k, ['lx']) for n, k in
             (('pa', 1), ('pb', 2), ('pc', 3), ('pd', 4), ('pe', 5), ('pf', 6), ('pg', 7), ('ph', 8), ('pk', 10), ('pj', 12),
              ('pl', 13), ('pm', 14), ('pn', 15), ('po', 18))]
    hrows.append(('LX', 'pv2', 'lx/VIRLX/G2.lean', 4, ['lx']))
    hrows += [('LX', 'pw1', 'lx/VIRLX/W.lean', 1, ['lx']), ('LX', 'pw2', 'lx/VIRLX/W.lean', 41, ['lx'])]   # row 794
    hg = ground(hrows, measure(d, 'HEAD', hrows))   # row 789: each marker's own arm (kent's NOTE 1 on #125)
    arms += [
        ('A34 `∀` in the statement is a premise: pa UNGROUNDED', hg[('LX', 'pa')] == 'UNGROUNDED'),
        ('A35 `Π` in the statement is a premise: pb UNGROUNDED', hg[('LX', 'pb')] == 'UNGROUNDED'),
        ('A36 the ASCII arrow `->` is a premise: pc UNGROUNDED', hg[('LX', 'pc')] == 'UNGROUNDED'),
        ('A37 `forall` is a premise: pd UNGROUNDED', hg[('LX', 'pd')] == 'UNGROUNDED'),
        ('A38 `let` in the statement (it ends the text early) refuses closedness: pe UNGROUNDED', hg[('LX', 'pe')] == 'UNGROUNDED'),
        ('A39 `have` in the statement refuses closedness: pf UNGROUNDED', hg[('LX', 'pf')] == 'UNGROUNDED'),
        ('A40 `admit` in the block is a sorry: pg UNGROUNDED', hg[('LX', 'pg')] == 'UNGROUNDED'),
        ('A41 `→` on the statement\'s SECOND line is a premise: ph UNGROUNDED', hg[('LX', 'ph')] == 'UNGROUNDED'),
        ('A42 a premise-free statement over two lines is closed: pk GROUNDED-CLOSED', hg[('LX', 'pk')] == 'GROUNDED-CLOSED'),
        ('A43 `forall` and `let` inside identifiers (Outlet.forallOk) are no premise: pj GROUNDED-CLOSED',
         hg[('LX', 'pj')] == 'GROUNDED-CLOSED'),
        ('A44 an INDENTED `variable` above (inside a section) is a binder: pv2 UNGROUNDED', hg[('LX', 'pv2')] == 'UNGROUNDED'),
        # row 793 (kent's NOTE 3 on #126: his three survivors, each now with an arm)
        ('A45 `sorry`/`admit` ENDING an identifier (nosorry, readmit) is no sorry: pl GROUNDED-CLOSED',
         hg[('LX', 'pl')] == 'GROUNDED-CLOSED'),
        ('A46 `sorry`/`admit` BEGINNING an identifier (sorryFree, admitOk) is no sorry: pm GROUNDED-CLOSED',
         hg[('LX', 'pm')] == 'GROUNDED-CLOSED'),
        ('A47 a premise-free statement whose `:=` is on its THIRD line is closed: pn GROUNDED-CLOSED',
         hg[('LX', 'pn')] == 'GROUNDED-CLOSED'),
        ('A48 `→` on the statement\'s THIRD line is a premise: po UNGROUNDED', hg[('LX', 'po')] == 'UNGROUNDED'),
        ('A49 the AUTOIMPLICIT census at the fixture: 2 lakefiles, 3 lines naming autoImplicit, 1 .lean file setting it false '
         '(on two lines)', autoimplicit_census(d, 'HEAD') == (2, 3, 1)),
    ]
    # row 794 (kent's NOTES 2-3 on #127): the printed line is read, and the window is bounded at its last line
    l50, l51 = autoimplicit_line('S', *autoimplicit_census(d, 'HEAD')), autoimplicit_line('S', 15, 0, 9)
    arms += [
        ('A50 the printed AUTOIMPLICIT line at the fixture carries its figures under their labels and, with lines naming '
         'autoImplicit, draws NO conclusion', '2 lakefiles, 3 lines' in l50 and '1 .lean files' in l50
         and 'holds in every file' not in l50 and 'no conclusion is drawn' in l50),
        ('A51 with 0 lines naming it (15 lakefiles, 9 files) the line draws the default\'s conclusion',
         '15 lakefiles, 0 lines' in l51 and '9 .lean files' in l51 and 'holds in every file' in l51),
        ('A52 `→` on the 40th line of a 40-line statement (the window\'s last) is a premise: pw1 UNGROUNDED',
         hg[('LX', 'pw1')] == 'UNGROUNDED'),
        ('A53 a premise-free statement whose `:=` is on its 40th line is closed: pw2 GROUNDED-CLOSED',
         hg[('LX', 'pw2')] == 'GROUNDED-CLOSED'),
    ]
    # row 795 (kent's NOTES 1-2 on #128): the conclusion's boundary at ONE line, and main() itself run on the fixture repo
    l54 = autoimplicit_line('S', 2, 1, 1)
    with open(f'{d}/lx-list.tsv', 'w', encoding='utf-8') as f:   # outside the fixture's commit: the census reads the commit
        f.write('LX\tfoo\tlx/VIRLX/A.lean:1\tlx\n')
    out = io.StringIO()
    old = sys.stdout
    sys.stdout = out
    try:
        rc55 = main(['--repo', d, '--sha', 'HEAD', '--list', f'{d}/lx-list.tsv'])
    except Exception:   # kent's NOTE 2 on #148: a crash here is A55's FAIL, not the run's (a mutant then reds an arm)
        rc55 = None
    finally:
        sys.stdout = old
    l55 = [ln for ln in out.getvalue().splitlines() if ln.startswith('AUTOIMPLICIT at HEAD:')]
    # row 796 (kent's NOTE 3 on #129): a figure's needle has a left boundary, so `1 .lean files` is not read inside `11 …`
    fig = lambda s, ln: re.search(r'(?<![0-9])' + re.escape(s), ln) is not None
    arms += [
        ('A54 with ONE line naming autoImplicit the line draws no conclusion (the boundary next to 0)',
         'holds in every file' not in l54 and 'no conclusion is drawn' in l54),
        ('A55 main() run on the fixture repo prints the census under its labels: 2 lakefiles, 3 lines, 1 .lean file',
         rc55 == 0 and len(l55) == 1 and fig('2 lakefiles, 3 lines', l55[0]) and fig('1 .lean files', l55[0])
         and 'no conclusion is drawn' in l55[0]),
    ]
    # row 796 (kent's NOTE 1 on #129, UNSAFE): main() at --sha c1, the fixture's EARLIER commit, so a census or a table read at
    # HEAD instead of the sha prints HEAD's figures (or crashes on a file HEAD lacks: a crash is this arm's FAIL, not the run's)
    out56 = io.StringIO()
    sys.stdout = out56
    try:
        rc56 = main(['--repo', d, '--sha', c1, '--list', f'{d}/lx-list.tsv'])
    except Exception:
        rc56 = None
    finally:
        sys.stdout = old
    o56 = out56.getvalue().splitlines()
    l56 = [ln for ln in o56 if ln.startswith(f'AUTOIMPLICIT at {c1}:')]
    t57 = [ln.split('\t') for ln in o56 if ln.startswith('LX\tfoo\t')]
    def run_main(argv):
        """main(argv) with stdout and stderr captured: (rc, out, err). A crash is rc None, the arm's FAIL and not the run's
        (a fallback to a checkout that is no repo, a mutant's temp dir, or a log path with no blob at the sha read)."""
        o_out, o_err, b_out, b_err = sys.stdout, sys.stderr, io.StringIO(), io.StringIO()
        sys.stdout, sys.stderr = b_out, b_err
        try:
            rc_ = main(argv)
        except Exception:
            rc_ = None
        finally:
            sys.stdout, sys.stderr = o_out, o_err
        return rc_, b_out.getvalue(), b_err.getvalue()
    # row 796 (kent's NOTE 2 on #129): an empty or missing value is refused (rc 2, a message), never a silent default; row 886
    # (kent's NOTE 3 on #130): all six such refusals are driven, one call each, and each call's own message must name ITS
    # option; (his NOTE 2) an option name given as the value is refused the same way, never read as the value
    lst = f'{d}/lx-list.tsv'
    said = lambda opt, r: r[0] == 2 and f'{opt} needs a value' in r[2] and 'unknown argument' not in r[2]
    r58 = [(o, run_main(a)) for o, a in (('--repo', ['--repo', '', '--list', lst]),
                                         ('--sha', ['--repo', d, '--sha', '', '--list', lst]),
                                         ('--list', ['--repo', d, '--list', '']),
                                         ('--repo', ['--list', lst, '--repo']),
                                         ('--sha', ['--repo', d, '--list', lst, '--sha']),
                                         ('--list', ['--repo', d, '--list']))]
    r59 = [(o, run_main(a)) for o, a in (('--sha', ['--repo', d, '--sha', '--list', lst]),
                                         ('--list', ['--repo', d, '--list', '--sha', 'HEAD']),
                                         ('--repo', ['--repo', '--sha', 'HEAD', '--list', lst]),
                                         # row 891 (kent's NOTE 1 on #131, his K5): option names other than --sha/--list,
                                         # and a `--` word that names no option, are refused the same way
                                         ('--sha', ['--repo', d, '--sha', '--repo', d, '--list', lst]),
                                         ('--sha', ['--repo', d, '--sha', '--x', '--list', lst]))]
    # row 891 (kent's NOTE 1 on #131, his K1 and K4): a value that is not an option name is READ: `-x` (one dash, the declared
    # form) is not refused, and a list path that contains `--` is not refused
    with open(lst, encoding='utf-8') as g, open(f'{d}/lx--list.tsv', 'w', encoding='utf-8') as f:
        f.write(g.read())
    r62a = run_main(['--repo', d, '--sha', '-x', '--list', lst])
    r62b = run_main(['--repo', d, '--sha', 'HEAD', '--list', f'{d}/lx--list.tsv'])
    # row 891 (kent's NOTE 2 on #131, his S1): an UNREADABLE row at the asked sha names THAT sha. pz2's declaration is
    # I.lean:4 at HEAD only (c1's I.lean has two lines), so the row is refused at c1 and read at HEAD (the control)
    with open(f'{d}/lx-pz2.tsv', 'w', encoding='utf-8') as f:
        f.write('LX\tpz2\tlx/VIRLX/I.lean:4\tlx\n')
    r63c1 = run_main(['--repo', d, '--sha', c1, '--list', f'{d}/lx-pz2.tsv'])
    r63h = run_main(['--repo', d, '--sha', 'HEAD', '--list', f'{d}/lx-pz2.tsv'])
    # row 901 (kent's NOTES 1-3 on #136, second read): a ref named `-y` (git update-ref takes it; git branch would not) on c1
    # is read as c1; a tree, a blob, an absent 40-hex and a range are each refused as not a commit; a --repo that is no
    # repository is refused naming --repo
    git(d, 'update-ref', 'refs/heads/-y', c1)
    r64 = run_main(['--repo', d, '--sha', '-y', '--list', lst])
    r64c = run_main(['--repo', d, '--sha', c1, '--list', lst])
    tb64 = lambda r: [ln for ln in (r[1] or '').splitlines() if ln.startswith('LX\t')]
    r65 = [run_main(['--repo', d, '--sha', s, '--list', lst])
           for s in (git(d, 'rev-parse', 'HEAD^{tree}').strip(), git(d, 'rev-parse', 'HEAD:lx/VIRLX/I.lean').strip(),
                     'f' * 40, f'{c1}..HEAD')]
    nr66 = os.path.join(top, 'norepo')   # a sibling of the fixture repo, so inside no repository (LOW 2: removed with top)
    os.makedirs(nr66)
    r66 = run_main(['--repo', nr66, '--sha', 'HEAD', '--list', lst])
    # kent's LOW 1 on #148: a --repo that is a SUBDIRECTORY of a repository passed the repo check, and ls-tree under it listed
    # only that subdirectory, so a correct pin read UNREADABLE (the pin blamed for the repo). Refused, naming the top level.
    r68 = run_main(['--repo', f'{d}/lx', '--sha', 'HEAD', '--list', lst])
    # kent's LOW on #148 round 2: a bare clone of the fixture and the fixture's .git directory have no top level and no prefix;
    # the tool reads objects only, so each reads as the top level does (round 2's head refused the bare one as no repository)
    bare69 = os.path.join(top, 'bare69.git')
    subprocess.run(['git', 'clone', '-q', '--bare', d, bare69], capture_output=True, check=True)
    r69t = run_main(['--repo', d, '--sha', c1, '--list', lst])
    r69 = [run_main(['--repo', p, '--sha', c1, '--list', lst]) for p in (bare69, f'{d}/.git')]
    lim67 = [ln for ln in o56 if ln.startswith('LIMITS: ')]   # the LIMITS line main() printed at the first commit (rc56)
    # row 886 (kent's NOTE 1 on #130): the ground column main() prints for lgx and lgy, at c1 and at HEAD (the logs differ)
    for nm, k in (('lgx', 1), ('lgy', 2)):
        with open(f'{d}/lx-{nm}.tsv', 'w', encoding='utf-8') as f:
            f.write(f'LX\t{nm}\tlx/VIRLX/J.lean:{k}\tlx\n')

    def ground_col(nm, at):
        rc_, out_, _ = run_main(['--repo', d, '--sha', at, '--list', f'{d}/lx-{nm}.tsv'])
        t = [ln.split('\t') for ln in out_.splitlines() if ln.startswith(f'LX\t{nm}\t')]
        return t[0][7] if rc_ == 0 and len(t) == 1 and len(t[0]) == 8 else None
    g60, g61 = (ground_col('lgx', c1), ground_col('lgx', 'HEAD')), (ground_col('lgy', c1), ground_col('lgy', 'HEAD'))
    arms += [
        ('A56 main() at --sha <the fixture\'s FIRST commit> prints THAT commit\'s census under its own sha: 3 lakefiles, '
         '4 lines, 0 .lean files (HEAD reads 2, 3, 1)',
         rc56 == 0 and len(l56) == 1 and fig('3 lakefiles, 4 lines', l56[0]) and fig('0 .lean files', l56[0])),
        ('A57 main() at --sha <the first commit> reads the TABLE at that commit: its header names the sha and foo\'s lib m1 is '
         '3 (HEAD reads 2: Old.lean applies foo only there)',
         rc56 == 0 and sum(1 for ln in o56 if ln.startswith(f'headline_apps at {c1}:')) == 1
         and len(t57) == 1 and t57[0][2] == '3'),
        ('A58 the six refusals (`--repo \'\'`, `--sha \'\'`, `--list \'\'`, and each option given last with no value): each '
         'rc 2, and each call\'s own message names its own option', len(r58) == 6 and all(said(o, r) for o, r in r58)),
        ('A59 an option name given as the value (`--sha --list L`, `--list --sha HEAD`, `--repo --sha HEAD …`, `--sha --repo D '
         '…`, `--sha --x …`) is refused: rc 2, the message names the option whose value is missing, never "unknown argument"',
         len(r59) == 5 and all(said(o, r) for o, r in r59)),
        ('A60 the build log is FOUND at the asked sha: lgx\'s probe has a clean log in the first commit only, so main() at '
         'that sha prints GROUNDED and at HEAD GROUNDED-UNLOGGED', g60 == ('GROUNDED', 'GROUNDED-UNLOGGED')),
        ('A61 the build log is READ at the asked sha: lgy\'s probe log prints sorryAx in the first commit and is clean at HEAD, '
         'so main() at that sha prints GROUNDED-UNLOGGED (never the favourable GROUNDED) and at HEAD GROUNDED',
         g61 == ('GROUNDED-UNLOGGED', 'GROUNDED')),
        ('A62 a value that is not an option name is READ, never refused: `--sha -x` (one dash) is taken as the sha (rc 2, '
         'refused as a sha that does not resolve, no table, no "needs a value"), and a list file whose name contains `--` prints foo\'s row (rc 0)',
         r62a[0] == 2 and '--sha -x does not resolve to a commit' in r62a[2] and 'needs a value' not in r62a[2] and not any(ln.startswith('LX\tfoo\t') for ln in r62a[1].splitlines())
         and r62b[0] == 0 and sum(1 for ln in r62b[1].splitlines() if ln.startswith('LX\tfoo\t')) == 1),
        ('A63 a row UNREADABLE at the asked sha is refused under THAT sha: pz2\'s declaration (I.lean:4) exists at HEAD only, so '
         'main() at the first commit returns 2 naming it in full, and at HEAD reads the row (rc 0)',
         r63c1[0] == 2 and f'is not its declaration at {c1}' in r63c1[1] and r63h[0] == 0),
        ('A64 a ref named `-y` on the first commit is READ as that commit: rc 0, its table rows equal the rows read at the first '
         'commit\'s sha, and the header names `-y` once',
         r64[0] == 0 and r64c[0] == 0 and len(tb64(r64)) > 0 and tb64(r64) == tb64(r64c)
         and sum(1 for ln in r64[1].splitlines() if ln.startswith('headline_apps at -y:')) == 1),
        ('A65 a tree sha, a blob sha, an absent 40-hex and a range are each refused: rc 2, "does not resolve to a commit"',
         len(r65) == 4 and all(r[0] == 2 and 'does not resolve to a commit' in r[2] for r in r65)),
        ('A66 a --repo that is no git repository is refused naming --repo: rc 2, "is not a git repository", never "does not '
         'resolve"', r66[0] == 2 and '--repo ' in r66[2] and 'is not a git repository' in r66[2] and 'does not resolve' not in r66[2]),
        ('A67 the printed LIMITS line carries both macro clauses (an O88 read, row 951): the under-crediting one (`macro_rules`, '
         '`syntax`, `elab` and `notation` bodies are not followed) and the over-crediting one (an identifier spelled like a macro '
         'token reads as an invocation), so the limit rides with the verdict, not in the docstring alone',
         rc56 == 0 and len(lim67) == 1 and all(f'`{k}`' in lim67[0] for k in ('macro_rules', 'syntax', 'elab', 'notation'))
         and 'bodies are not followed' in lim67[0] and 'spelled like a macro token reads as an invocation' in lim67[0]),
        ('A68 a --repo that is a subdirectory of the fixture repository (lx/) is refused, naming --repo and the top level: rc 2, '
         '"not its top level", never an UNREADABLE pin (kent\'s LOW 1 on #148)',
         r68[0] == 2 and '--repo ' in r68[2] and 'not its top level' in r68[2] and os.path.realpath(d) in r68[2]
         and 'UNREADABLE' not in (r68[1] or '')),
        ('A69 a bare clone of the fixture repository, and its .git directory, read at the first commit exactly as the top level '
         'does: rc 0 each, and stdout byte-equal to the top level\'s (kent\'s LOW on #148 round 2)',
         r69t[0] == 0 and len(tb64(r69t)) > 0 and all(r[0] == 0 and r[1] == r69t[1] for r in r69)),
    ]
    fails = 0
    for label, ok in arms:
        print(('   PASS ' if ok else '   FAIL ') + label)
        fails += 0 if ok else 1
    print(f'   selftest: {len(arms)} arms, {fails} failed')
    return 1 if fails else 0


MUTANTS = {   # each switches ONE shape of this instrument off; its selftest must then FAIL (red backwards)
    'nostrip': ("    return out.getvalue()\n", "    return src\n"),
    'nokind': ("    return 'red' if red or ctl else 'wit' if '/probes/' in path else 'lib'\n", "    return 'lib'\n"),
    'noattempts': ("    red = '/mutants/' in path or '/attempts/' in path\n", "    red = '/mutants/' in path\n"),
    'nomutprobe': ("    ctl = '/probes/' in path and base.startswith(('Mut', 'Ctl'))\n", "    ctl = False\n"),
    'noblock': ("    return set(range(dline, end + 1))\n", "    return {dline}\n"),
    'auditnarrow': ("AUDIT = re.compile(r'^\\s*#[A-Za-z_]+')", "AUDIT = re.compile(r'^\\s*#(print|check)\\b')"),
    'nocols': ("        if len(cols) not in (4, 5):\n", "        if False:\n"),
    'noclosed': ("        if ':' not in grp or grp.split(':', 1)[1].strip() != 'Nat':\n", "        if False:\n"),
    'nocopy': ("            if f != dpath and declares(blob(f), name):\n", "            if False:\n"),
    'nochain': ("    fix('GROUNDED', lambda e: e in names and any(st[k] in GROUNDS for k in byname[e]))\n",
                "    fix('GROUNDED', lambda e: True)\n"),
    'noopen': ("    fix('OPEN', lambda e: e not in names or any(st[k] == 'OPEN' for k in byname[e]))\n",
               "    fix('OPEN', lambda e: e not in names)\n"),
    'noprefix': ("r'\\b(theorem|lemma)\\s+(?:' + IDC + r'+\\.)*' + re.escape(name)", "r'\\b(theorem|lemma)\\s+' + re.escape(name)"),
    'nomacro': ("        mm = MACRO.match(raw[j])\n", "        mm = None\n"),
    'nologcheck': ("        return loggrep[key]\n", "        return True\n"),
    'nosorry': ("        if re.search(r'(?<!' + IDC + r')sorry(?!' + IDC + r')', strip_comments(blob(f))):\n", "        if False:\n"),
    # row 781: the GROUNDED-CLOSED shape, and each of its four conditions beside the binder reading (noclosed's)
    'noselfclosed': ("          else 'GROUNDED-CLOSED' if res[(l, n)].get('selfclosed')\n", "          else 'UNGROUNDED' if True\n"),
    'noselfchain': ("GROUNDS = ('GROUNDED', 'GROUNDED-CLOSED')\n", "GROUNDS = ('GROUNDED',)\n"),
    'noroots': ("            st[(l, n)] = 'GROUNDED'\n", "            pass\n"),
    # row 789 (kent's eight surviving mutants on #125, each now with an arm that must go red)
    'nofasym': ("PREMISE = re.compile(r'∀|Π|→|->|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')\n",
                "PREMISE = re.compile(r'Π|→|->|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')\n"),
    'nopi': ("PREMISE = re.compile(r'∀|Π|→|->|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')\n",
             "PREMISE = re.compile(r'∀|→|->|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')\n"),
    'noascii': ("PREMISE = re.compile(r'∀|Π|→|->|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')\n",
                "PREMISE = re.compile(r'∀|Π|→|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')\n"),
    'nowords': ("PREMISE = re.compile(r'∀|Π|→|->|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')\n",
                "PREMISE = re.compile(r'∀|Π|→|->|(?<!' + IDC + r')(?:zzzzz)(?!' + IDC + r')')\n"),
    'noguards': ("PREMISE = re.compile(r'∀|Π|→|->|(?<!' + IDC + r')(?:forall|let|have)(?!' + IDC + r')')\n",
                 "PREMISE = re.compile(r'∀|Π|→|->|(?:forall|let|have)')\n"),
    'noadmit': ("SORRY = re.compile(r'(?<!' + IDC + r')(?:sorry|admit)(?!' + IDC + r')')\n",
                "SORRY = re.compile(r'(?<!' + IDC + r')(?:sorry)(?!' + IDC + r')')\n"),
    'window1': ("    s, depth, start = '\\n'.join(code[j:j + 40])[m.end():], 0, None\n",
                "    s, depth, start = '\\n'.join(code[j:j + 1])[m.end():], 0, None\n"),
    'varcol0': ("VARIABLE = re.compile(r'^\\s*variable(?!' + IDC + r')')\n", "VARIABLE = re.compile(r'^variable(?!' + IDC + r')')\n"),
    'nostmt': ("        acc['stmt'] = ' '.join((own_statement(strip_comments(blob(dpath)).split('\\n'), dline - 1) or '').split())\n",
               "        acc['stmt'] = ''\n"),
    'nopremise': ("            and not PREMISE.search(stmt)\n", "            and True\n"),
    'novariable': ("            and not any(VARIABLE.match(c) for c in code[:dline - 1])\n", "            and True\n"),
    'noselfsorry': ("            and not any(SORRY.search(code[k - 1]) for k in own_block(raw, dline)))\n", "            and True)\n"),
    'noselflib': ("               'selfclosed': kind(dpath) == 'lib' and self_closed(lines, strip_comments(blob(dpath)).split('\\n'), "
                  "dline)}\n", "               'selfclosed': self_closed(lines, strip_comments(blob(dpath)).split('\\n'), dline)}\n"),
    # row 793 (kent's three survivors on #126, and the census): each must now red its own arm
    'sorrylb': ("SORRY = re.compile(r'(?<!' + IDC + r')(?:sorry|admit)(?!' + IDC + r')')\n",
                "SORRY = re.compile(r'(?:sorry|admit)(?!' + IDC + r')')\n"),
    'sorryla': ("SORRY = re.compile(r'(?<!' + IDC + r')(?:sorry|admit)(?!' + IDC + r')')\n",
                "SORRY = re.compile(r'(?<!' + IDC + r')(?:sorry|admit)')\n"),
    'window2': ("    s, depth, start = '\\n'.join(code[j:j + 40])[m.end():], 0, None\n",
                "    s, depth, start = '\\n'.join(code[j:j + 2])[m.end():], 0, None\n"),
    'stmt2lines': ("            and not PREMISE.search(stmt)\n",
                   "            and not PREMISE.search('\\n'.join(stmt.split('\\n')[:2]))\n"),
    'nolakefile': ("    lake = [f for f in files if f.rsplit('/', 1)[-1].startswith('lakefile')]\n", "    lake = []\n"),
    # row 794 (kent's surviving mutants on #127, each now red at its arm): Pm21-Pm25, the fixed conclusion, and the window
    'censusswap': ("    return len(lake), lines, len([ln for ln in r.stdout.decode('utf-8', 'replace').splitlines() if ln.strip()])\n",
                   "    return lines, len(lake), len([ln for ln in r.stdout.decode('utf-8', 'replace').splitlines() if ln.strip()])\n"),
    'censuslake2': ("    return len(lake), lines, len([ln for ln in r.stdout.decode('utf-8', 'replace').splitlines() if ln.strip()])\n",
                    "    return len(lake), len(lake), len([ln for ln in r.stdout.decode('utf-8', 'replace').splitlines() if ln.strip()])\n"),
    'censusgrepl': ("    r = subprocess.run(['git', '-C', repo, 'grep', '-l', '-E', r'^[[:space:]]*set_option[[:space:]]+autoImplicit"
                    "[[:space:]]+false',\n",
                    "    r = subprocess.run(['git', '-C', repo, 'grep', '-E', r'^[[:space:]]*set_option[[:space:]]+autoImplicit"
                    "[[:space:]]+false',\n"),
    'labelswap': ("    return (f'AUTOIMPLICIT at {sha}: {nl} lakefiles, {nln} lines in them naming autoImplicit ({why}); '\n",
                  "    return (f'AUTOIMPLICIT at {sha}: {nln} lakefiles, {nl} lines in them naming autoImplicit ({why}); '\n"),
    'fixedtext': ("    if nln == 0:\n", "    if True:\n"),
    'stmt39lines': ("            and not PREMISE.search(stmt)\n",
                    "            and not PREMISE.search('\\n'.join(stmt.split('\\n')[:39]))\n"),
    'window39': ("    s, depth, start = '\\n'.join(code[j:j + 40])[m.end():], 0, None\n",
                 "    s, depth, start = '\\n'.join(code[j:j + 39])[m.end():], 0, None\n"),
    # row 795 (kent's three survivors on #128, Pm27-Pm29, and the arm that runs main())
    'conclude3': ("    if nln == 0:\n", "    if nln < 3:\n"),
    'callrev': ("    print(autoimplicit_line(sha, *autoimplicit_census(repo, commit)))\n",
                "    print(autoimplicit_line(sha, *reversed(autoimplicit_census(repo, commit))))\n"),
    'lakefiletoml': ("    lake = [f for f in files if f.rsplit('/', 1)[-1].startswith('lakefile')]\n",
                     "    lake = [f for f in files if f.rsplit('/', 1)[-1] == 'lakefile.toml']\n"),
    # main() ignoring --repo, as a RUNNABLE mutant (the first form, dropping the assignment, crashed in the mutant's temp dir,
    # which the harness rightly refuses to count as red): it reads the repo of the working directory instead
    'norepo': ("    repo = repo or git(HERE, 'rev-parse', '--show-toplevel').strip()\n",
               "    repo = git(os.getcwd(), 'rev-parse', '--show-toplevel').strip()\n"),
    # row 796 (kent's NOTE 1 on #129, UNSAFE: Pm35-Pm41, each a read at HEAD where the sha was asked), the report's own label,
    # and NOTE 2's refusal; each must red A56, A57 or A58
    'labelhead': ("    print(autoimplicit_line(sha, *autoimplicit_census(repo, commit)))\n",
                  "    print(autoimplicit_line('HEAD', *autoimplicit_census(repo, commit)))\n"),
    'censushead': ("    print(autoimplicit_line(sha, *autoimplicit_census(repo, commit)))\n",
                   "    print(autoimplicit_line(sha, *autoimplicit_census(repo, 'HEAD')))\n"),
    'lslakehead': ("    files = git(repo, 'ls-tree', '-r', '--name-only', sha).splitlines()\n",
                   "    files = git(repo, 'ls-tree', '-r', '--name-only', 'HEAD').splitlines()\n"),
    'lakereadhead': ("    lines = sum(1 for f in lake for ln in git(repo, 'show', f'{sha}:{f}').split('\\n') if 'autoImplicit' in ln)\n",
                     "    lines = sum(1 for f in lake for ln in git(repo, 'show', f'HEAD:{f}').split('\\n') if 'autoImplicit' in ln)\n"),
    'grephead': ("                        sha, '--', '*.lean'], capture_output=True)   # rc 1 is \"no match\": counted as 0, never "
                 "raised\n",
                 "                        'HEAD', '--', '*.lean'], capture_output=True)\n"),
    'tablelshead': ("    files = [f for f in git(repo, 'ls-tree', '-r', '--name-only', sha).splitlines() if f.endswith('.lean')]\n",
                    "    files = [f for f in git(repo, 'ls-tree', '-r', '--name-only', 'HEAD').splitlines() if f.endswith('.lean')]\n"),
    'tableblobhead': ("            cache[f] = git(repo, 'show', f'{sha}:{f}')\n",
                      "            cache[f] = git(repo, 'show', f'HEAD:{f}')\n"),
    'reporthead': ("    report(sha, rows, res)\n", "    report('HEAD', rows, res)\n"),
    'emptyrepo': ("            if not v or v.startswith('--'):\n", "            if v is None or v.startswith('--'):\n"),
    # row 886 (kent's three NOTES on #130): the option name taken as a value (NOTE 2), the six refusals each read with its
    # own message (NOTE 3), and the build-log lookup's two reads of the sha (NOTE 1: his Pm45, Pm46)
    'optvalue': ("            if not v or v.startswith('--'):\n", "            if not v:\n"),
    'emptyrepoonly': ("            if not v or v.startswith('--'):\n",
                      "            if v is None or (a == '--repo' and v == '') or v.startswith('--'):\n"),
    'msgfixed': ("                print(f'{a} needs a value', file=sys.stderr)\n",
                 "                print('--repo needs a value', file=sys.stderr)\n"),
    'loggrephead': ("            r = subprocess.run(['git', '-C', repo, 'grep', '-l', '-F', f'file={rel} file_sha256={h}', sha, '--', "
                    "f'{p}/logs/'],\n",
                    "            r = subprocess.run(['git', '-C', repo, 'grep', '-l', '-F', f'file={rel} file_sha256={h}', 'HEAD', "
                    "'--', f'{p}/logs/'],\n"),
    'logshowhead': ("                t = git(repo, 'show', f'{sha}:{ln.split(\":\", 1)[1]}')\n",
                    "                t = git(repo, 'show', f'HEAD:{ln.split(\":\", 1)[1]}')\n"),
    # row 891 (kent's two NOTES on #131: his K1, K4, K5 survived A59, his S1 survived everything)
    'refusedash': ("            if not v or v.startswith('--'):\n", "            if not v or v.startswith('-'):\n"),
    'refuseanywhere': ("            if not v or v.startswith('--'):\n", "            if not v or '--' in v:\n"),
    'refusenames': ("            if not v or v.startswith('--'):\n", "            if not v or v in ('--sha', '--list'):\n"),
    'unreadablehead': ("is not its declaration at {sha if shown is None else shown}')\n", "is not its declaration at HEAD')\n"),
    # kent's NOTE 1 on #136 (his X1): the parser CRASHES on a one-dash value before any git read; A62 must not pass on a crash.
    'crashdash': ("            if not v or v.startswith('--'):\n",
                  "            if v and v.startswith('-') and not v.startswith('--'):\n                raise RuntimeError(v)\n"
                  "            if not v or v.startswith('--'):\n"),
    'noverify': ("    if rv.returncode != 0:\n", "    if False:\n"),
    # kent's NOTES 1-3 on #136 (second read, row 901): the raw string passed on; no `^{commit}` peel; no repo check first
    'rawsha': ("        res = measure(repo, commit, rows, shown=sha)\n", "        res = measure(repo, sha, rows, shown=sha)\n"),
    'nopeel': ("'--end-of-options', f'{sha}^{{commit}}'],\n", "'--end-of-options', sha],\n"),
    'norepocheck': ("    if subprocess.run(['git', '-C', repo, 'rev-parse', '--git-dir'], capture_output=True).returncode != 0:\n",
                    "    if False:\n"),
    # kent's LOW 1 and NOTE 2 on #148 (row 951): a subdirectory taken as the repo; rev-parse without --verify (his M2, which
    # crashed A55's call before A55 had a crash guard, so the runner could not score it)
    'nosubdircheck': ("    if pf:\n", "    if False:\n"),
    # kent's LOW on #148's round 2: d983761f's check, which refused a bare repository (no top level) as no repository
    'bareasnorepo': ("    if pf:\n", "    if pf or subprocess.run(['git', '-C', repo, 'rev-parse', '--show-toplevel'],\n"
                     "                                capture_output=True).returncode != 0:\n"),
    'noverifyflag': ("'rev-parse', '--verify', '--quiet', '--end-of-options', f'{sha}^{{commit}}'],\n",
                     "'rev-parse', '--quiet', '--end-of-options', f'{sha}^{{commit}}'],\n"),
    # an O88 read (row 951): the over-crediting macro clause printed in the docstring only, as before row 951
    'nooverlimit': ("          '`macro_rules`, `syntax`, `elab` and `notation` bodies are not followed, and an ordinary identifier spelled like a '\n"
                    "          'macro token reads as an invocation (row 690; the second clause can over-credit, row 951); closedness",
                    "          'other macro forms are not followed (row 690); closedness"),
}


def mutants():
    d = tempfile.mkdtemp(prefix='headline-apps-mutants-')
    try:
        return mutants_in(d)
    finally:
        shutil.rmtree(d, ignore_errors=True)   # HA-MUTANTS-CLEANUP (kent's LOW 2 on #148: the copies' dir, removed at every exit)


def mutants_in(d):
    print('== mutants (each must make the selftest FAIL)')
    src = open(os.path.abspath(__file__), encoding='utf-8').read()
    bad = 0
    for k, (old, new) in MUTANTS.items():
        if src.count(old) != 1:
            print(f'   {k}: anchor found {src.count(old)} times, NOT RUN')
            bad += 1
            continue
        p = os.path.join(d, f'mut_{k}.py')
        with open(p, 'w', encoding='utf-8') as f:
            f.write(src.replace(old, new))
        # row 796 (kent's NOTE 4 on #129): run from the tool's own checkout, so a mutant reading the cwd's repo (norepo) is
        # judged by its arms, not by a crash of a cwd that is no repo
        r = subprocess.run([sys.executable, '-I', p, '--selftest'], capture_output=True, text=True, cwd=HERE)
        fails = [ln.split()[1] for ln in r.stdout.splitlines() if ln.strip().startswith('FAIL')]
        ok = r.returncode == 1 and fails
        print(f"   {k}: selftest rc={r.returncode}, FAIL arms {fails} {'(RED, as required)' if ok else '(NOT red)'}")
        bad += 0 if ok else 1
    print(f'   mutants: {len(MUTANTS)}, {bad} not red')
    return 1 if bad else 0


def main(argv):
    if argv[:1] == ['--selftest']:
        return selftest()
    if argv[:1] == ['--mutants']:
        return mutants()
    sha, lst, repo = 'HEAD', os.path.join(HERE, 'HEADLINES-L1L5.tsv'), None
    it = iter(argv)
    for a in it:
        if a in ('--sha', '--list', '--repo'):
            v = next(it, None)
            # row 796 (kent's NOTE 2 on #129): `--repo ''` fell back silently, a trailing option raised; row 886 (kent's
            # NOTE 2 on #130): `--sha --list <path>` took the option name as the sha and refused the path, naming the wrong thing
            if not v or v.startswith('--'):
                print(f'{a} needs a value', file=sys.stderr)
                return 2
        if a == '--sha':
            sha = v
        elif a == '--list':
            lst = v
        elif a == '--repo':   # row 795: another checkout (the selftest runs main() on its fixture repo this way)
            repo = v
        else:
            print(f'unknown argument {a}', file=sys.stderr)
            return 2
    repo = repo or git(HERE, 'rev-parse', '--show-toplevel').strip()
    # kent's NOTE 3 on #136 (second read): a --repo that is no repository was refused as a sha that does not resolve. The
    # repo is the cause, so it is checked first and named.
    if subprocess.run(['git', '-C', repo, 'rev-parse', '--git-dir'], capture_output=True).returncode != 0:
        print(f'--repo {repo} is not a git repository', file=sys.stderr)
        return 2
    # kent's LOW 1 on #148: a subdirectory passed `--git-dir`, and every later git call then read under it (ls-tree lists only
    # that subdirectory), so a correct pin was called UNREADABLE. The top level is named, never silently taken in its place.
    # Round 2 (kent's LOW on d983761f): the test is the PREFIX, not `--show-toplevel`, which fails in a bare repository and in
    # a .git directory, both correct inputs (this tool reads objects only). Only a work tree's subdirectory has a prefix.
    pf = subprocess.run(['git', '-C', repo, 'rev-parse', '--show-prefix'], capture_output=True).stdout.decode().strip()
    if pf:
        top = os.path.realpath(git(repo, 'rev-parse', '--show-toplevel').strip())
        print(f'--repo {repo} is {pf} inside a repository, not its top level ({top})', file=sys.stderr)
        return 2
    # kent's NOTE 1 on #136: a sha git cannot resolve went to git as is, and `-x` was read as an OPTION (`git ls-tree -r
    # --name-only -x`, rc 129): main() crashed. Resolve it first, with --end-of-options, and refuse what is not a commit.
    rv = subprocess.run(['git', '-C', repo, 'rev-parse', '--verify', '--quiet', '--end-of-options', f'{sha}^{{commit}}'],
                        capture_output=True)
    if rv.returncode != 0:
        print(f'--sha {sha} does not resolve to a commit in {repo}', file=sys.stderr)
        return 2
    # kent's NOTE 1 on #136 (second read): the VERIFIED commit, never the given string, reaches every later git call (a ref
    # named `-y` resolves above, and as a raw string ls-tree would read it as an option); the given string is kept for display.
    commit = rv.stdout.decode().strip()
    rows = read_list(lst)
    try:
        res = measure(repo, commit, rows, shown=sha)
    except ValueError as e:
        print(e)
        return 2
    report(sha, rows, res)
    print(autoimplicit_line(sha, *autoimplicit_census(repo, commit)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
