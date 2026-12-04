#!/usr/bin/env python3
"""headline_apps.py — applications per published headline (STATUS row 674): makes a headline that nothing applies VISIBLE
without a refuter pass (the 2026-12-03 L1–L5 statement pass found ten such by hand; rows 671–673 witnessed them).

Every count is read from git objects at a named sha, never from the working tree. Usage:
  python3 -I harness/headline_apps.py [--sha HEAD] [--list harness/HEADLINES-L1L5.tsv]
  python3 -I harness/headline_apps.py --selftest     # each arm is a plant the instrument must SEE; prints the arm count
  python3 -I harness/headline_apps.py --mutants      # four copies, each with one shape switched off: each selftest must FAIL
Exit: 0 read; 1 a selftest arm failed; 2 a list row could not be read (its pin is not that declaration: UNREADABLE).

The list (tab-separated): layer, name, decl (path:line of THE declaration), search (the project directories whose .lean files
can apply it: the layer's own and the layers that require it).
TWO AXES per headline, over every tracked .lean file under its search directories at the sha:
  m1  LINES that use the name as an identifier in comment-stripped code (line and nested block comments, docstrings and
      strings removed), the headline's OWN declaration (its pinned line to the next column-0 line: a recursive call is not an
      application) and every `#`-command line (#print, #check, #closure, …) excluded;
  m2  raw token OCCURRENCES of the name in the blob (no comment stripping), the same lines excluded.
  m1 ≤ m2 always; m1 = 0 < m2 means "named only in comments or docstrings".
Each axis is split by path: lib (the library and everything else), wit (any …/probes/…), red (any …/mutants/…).

LIMITS (printed beside the table):
  - Text, not elaborated terms: a local binder, a field or another namespace's declaration with the same name counts as a use;
    a use that never writes the name (a simp set, an instance, a notation) is not seen.
  - The population is the search directories only (the layer projects); compiler/, s3/, k5/, k7/, deflate/ are not read.
  - The list is a snapshot of the headlines; a headline not on it is not counted.
  - A declaration's extent is read by layout (the next column-0 line ends it), not by the parser.
"""
import io
import os
import re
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


def count_file(text, name, skip_line=None):
    """(m1, m2) for one file's text: m1 lines of comment-stripped code using `name`; m2 raw occurrences."""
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
        m2 += len(tok.findall(r))
    return m1, m2


def kind(path):
    return 'wit' if '/probes/' in path else 'red' if '/mutants/' in path else 'lib'


def read_list(path):
    rows = []
    for ln in open(path, encoding='utf-8').read().splitlines():
        if not ln.strip() or ln.startswith('#') or ln.startswith('layer\t'):
            continue
        layer, name, decl, search = ln.split('\t')
        dpath, dline = decl.rsplit(':', 1)
        rows.append((layer, name, dpath, int(dline), search.split()))
    return rows


def measure(repo, sha, rows):
    """{(layer, name): {'lib': [m1, m2], 'wit': [...], 'red': [...]}}, or raises ValueError on an unreadable pin."""
    files = [f for f in git(repo, 'ls-tree', '-r', '--name-only', sha).splitlines() if f.endswith('.lean')]
    cache = {}

    def blob(f):
        if f not in cache:
            cache[f] = git(repo, 'show', f'{sha}:{f}')
        return cache[f]
    res = {}
    for layer, name, dpath, dline, search in rows:
        lines = blob(dpath).split('\n') if dpath in files else []
        if not (0 < dline <= len(lines)) or not re.search(r'\b(theorem|lemma)\s+' + re.escape(name) + r'(?!' + IDC + r')',
                                                           lines[dline - 1]):
            raise ValueError(f'UNREADABLE: {layer} {name}: {dpath}:{dline} is not its declaration at {sha}')
        acc = {'lib': [0, 0], 'wit': [0, 0], 'red': [0, 0]}
        for f in files:
            if f.split('/', 1)[0] not in search or '/.lake/' in f or f.startswith('.lake'):
                continue
            m1, m2 = count_file(blob(f), name, dline if f == dpath else None)
            acc[kind(f)][0] += m1
            acc[kind(f)][1] += m2
        res[(layer, name)] = acc
    return res


def report(sha, rows, res):
    print(f'headline_apps at {sha}: {len(rows)} headlines (m1 = code lines using the name; m2 = raw occurrences)')
    print('layer\tname\tlib m1\tlib m2\twit m1\tred m1')
    for layer, name, *_ in rows:
        a = res[(layer, name)]
        print(f"{layer}\t{name}\t{a['lib'][0]}\t{a['lib'][1]}\t{a['wit'][0]}\t{a['red'][0]}")
    nolib = [f'{l}.{n}' for l, n, *_ in rows if res[(l, n)]['lib'][0] == 0]
    none_ = [f'{l}.{n}' for l, n, *_ in rows if res[(l, n)]['lib'][0] == 0 and res[(l, n)]['wit'][0] == 0]
    comment_only = [f'{l}.{n}' for l, n, *_ in rows if res[(l, n)]['lib'][0] == 0 < res[(l, n)]['lib'][1]]
    print(f'VERDICT: no library application: {len(nolib)} {nolib}')
    print(f'VERDICT: no application at all (library or probes): {len(none_)} {none_}')
    print(f'VERDICT: named only in library comments or docstrings: {len(comment_only)} {comment_only}')
    print('LIMITS: text, not elaborated terms (a same-named binder counts; a name never written is not seen); the population '
          'is the search directories only; the list is a snapshot.')


def selftest():
    print('== selftest (each arm is a plant the instrument must SEE)')
    d = tempfile.mkdtemp(prefix='headline-apps-selftest-')
    os.makedirs(f'{d}/lx/VIRLX'); os.makedirs(f'{d}/lx/probes'); os.makedirs(f'{d}/lx/mutants')
    files = {
        'lx/VIRLX/A.lean': ('theorem foo : True := trivial\n'          # 1  the declaration (excluded)
                            'theorem zap : True := trivial\n'           # 2  declared, never used
                            'theorem qux : True := trivial\n'           # 3  declared, named only in comments
                            '-- foo and qux in a line comment\n'        # 4
                            '/- foo in a block /- nested foo -/ still -/\n'  # 5
                            '/-- doc: foo -/\n'                          # 6
                            'theorem bar : True := foo\n'               # 7  ONE code use
                            'theorem baz : True := X.foo\n'             # 8  a qualified use counts
                            'theorem foo₁ : True := trivial\n'          # 9  a longer identifier: not foo
                            'def foo_bar := "foo in a string"\n'        # 10 not foo (identifier and string)
                            '#print axioms foo\n'                        # 11 audit (excluded)
                            '#closure foo\n'                             # 12 any #-command (excluded)
                            'theorem rec : True := by\n'                 # 13 rec's declaration
                            '  exact rec\n'                              # 14 its recursive call: inside its own block
                            'theorem after : True := rec\n'),            # 15 ONE application of rec
        'lx/probes/W.lean': 'example : True := foo\n',
        'lx/mutants/R.lean': 'example : True := foo\n',
    }
    for p, s in files.items():
        with open(f'{d}/{p}', 'w', encoding='utf-8') as f:
            f.write(s)
    git(d, 'init', '-q'); git(d, 'add', '.')
    git(d, '-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-q', '-m', 'fixture')
    rows = [('LX', 'foo', 'lx/VIRLX/A.lean', 1, ['lx']), ('LX', 'zap', 'lx/VIRLX/A.lean', 2, ['lx']),
            ('LX', 'qux', 'lx/VIRLX/A.lean', 3, ['lx']), ('LX', 'rec', 'lx/VIRLX/A.lean', 13, ['lx'])]
    res = measure(d, 'HEAD', rows)
    foo, zap, qux, rec = res[('LX', 'foo')], res[('LX', 'zap')], res[('LX', 'qux')], res[('LX', 'rec')]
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
    ]
    try:
        measure(d, 'HEAD', [('LX', 'foo', 'lx/VIRLX/A.lean', 7, ['lx'])])
        stale = False
    except ValueError:
        stale = True
    arms.append(('A7 a stale pin (line 7 is not foo\'s declaration) is UNREADABLE', stale))
    fails = 0
    for label, ok in arms:
        print(('   PASS ' if ok else '   FAIL ') + label)
        fails += 0 if ok else 1
    print(f'   selftest: {len(arms)} arms, {fails} failed')
    return 1 if fails else 0


MUTANTS = {   # each switches ONE shape of this instrument off; its selftest must then FAIL (red backwards)
    'nostrip': ("    return out.getvalue()\n", "    return src\n"),
    'nokind': ("    return 'wit' if '/probes/' in path else 'red' if '/mutants/' in path else 'lib'\n", "    return 'lib'\n"),
    'noblock': ("    return set(range(dline, end + 1))\n", "    return {dline}\n"),
    'auditnarrow': ("AUDIT = re.compile(r'^\\s*#[A-Za-z_]+')", "AUDIT = re.compile(r'^\\s*#(print|check)\\b')"),
}


def mutants():
    print('== mutants (each must make the selftest FAIL)')
    src = open(os.path.abspath(__file__), encoding='utf-8').read()
    d = tempfile.mkdtemp(prefix='headline-apps-mutants-')
    bad = 0
    for k, (old, new) in MUTANTS.items():
        if src.count(old) != 1:
            print(f'   {k}: anchor found {src.count(old)} times, NOT RUN')
            bad += 1
            continue
        p = os.path.join(d, f'mut_{k}.py')
        with open(p, 'w', encoding='utf-8') as f:
            f.write(src.replace(old, new))
        r = subprocess.run([sys.executable, '-I', p, '--selftest'], capture_output=True, text=True)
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
    sha, lst = 'HEAD', os.path.join(HERE, 'HEADLINES-L1L5.tsv')
    it = iter(argv)
    for a in it:
        if a == '--sha':
            sha = next(it)
        elif a == '--list':
            lst = next(it)
        else:
            print(f'unknown argument {a}', file=sys.stderr)
            return 2
    repo = git(HERE, 'rev-parse', '--show-toplevel').strip()
    rows = read_list(lst)
    try:
        res = measure(repo, sha, rows)
    except ValueError as e:
        print(e)
        return 2
    report(sha, rows, res)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
