#!/usr/bin/env python3
"""open_census.py — the opened-name collision census a port's pin runs BEFORE it is pinned (row 722, after bf-433).

usage: python3 -I tools/open_census.py [--dry DIR] FILE...   (any cwd; the declaration index is read from this repo; --dry DIR
       resolves an import the tree does not hold by its last component in DIR, for a generator's dry run)
       python3 -I tools/open_census.py --selftest   (row 759's plant, its control and the old reading as a mutant)

bf-433 (GreenCaresFixedCvV2): `open Brownfield.CS (… encW …)` and `open VIRC` both gave `encW` at the same level, so every use
was `Ambiguous term`. No pre-pin check had looked for it. This tool is that check, for any Lean file (in the tree or a dry run):

  * an OPENED name `n` from `open P (… n …)` COLLIDES when a declaration with the short name `n` lives directly in a namespace
    the same file opens WHOLE (`open VIRC VIRL1 …`), or in another `open Q (… n …)` of the file (Q ≠ P);
  * it is SHADOWED when `n` is declared in the file's own namespace or one enclosing it (`Brownfield.S2BS.n`, `Brownfield.n`,
    root `n`): Lean takes that one silently;
  * a name the file DECLARES is REDECLARED when the same full name is declared in another file of the index.

The index: every `theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom` under compiler/, l1/, l2/, s3/ and
brownfield/Brownfield/ (namespace/section/end tracked per file). COLLIDES and SHADOWED count only declarations in the file's
transitive IMPORT CLOSURE (a same-named declaration in a module it does not import is not in scope; their number is printed);
REDECLARED is tree-wide. LIMITS (printed with every verdict): Lean core and mathlib are
not indexed; a constructor, a structure field, a `where` auxiliary or a `mutual` block's inner names are not declarations here;
an `export` is not followed. A COLLIDES/SHADOWED/REDECLARED line is a finding; "0" is a claim only about the index.
Exit 0 with no finding, 1 with any, 2 on a usage error.

Row 759 (found at row 756): an `open P (a b` whose `(` closes on a LATER line was read one line at a time, so `P` and `(a` were
taken as WHOLE opens and the continuation's names were never read (a wrapped `open Brownfield.CS (bv32` / `  encW)` beside
`open VIRC` read 0 findings; on one line it reads COLLIDES). An `open` whose parentheses do not balance is now joined with its
continuation lines (each with its `--` comment cut) before it is parsed.

Row 832 (found at row 831's pin): a WHOLE open on an indented continuation line, `open VIRC … Brownfield.S2BW4` / `  Brownfield.WRD
Brownfield.WR4K` (X86WitW4Main), balances its parentheses, so row 759's join never fired and the census listed 9 opens of 11:
its "0 findings" did not cover the two namespaces on the second line. Lean's `open` takes names at a column greater than its own,
so an indented line whose first token is a name (or a `(` list) now continues the open, unless the open ended with `in`; a
command keyword, a comment or a blank line ends it. LIMIT: an `open` not at column 0 is not read (OPEN is anchored).

Row 1095: the `end` of a `mutual` block was taken for the namespace's, so what stands behind such a block was
indexed one namespace too far out: a false SHADOWED, and a COLLIDES that would not have been seen. (Row 1097: 46 of the 1,075
files that are indexed have such a block, and in 39 of them the index was wrong, 673 names; this said 45 files. All 2,465
`end`s of the layer's 1,537 files close what was opened last, by a stack written apart from this one.)
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ROOTS = ['compiler', 'l1', 'l2', 's3', os.path.join('brownfield', 'Brownfield')]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+"
                  r"([^\s:({\[⦃]+)")
NS = re.compile(r'^namespace\s+(\S+)')
SEC = re.compile(r'^(?:(?:noncomputable\s+)?section|mutual)\b')     # each of them has an `end` of its own, and none gives a name
END = re.compile(r'^end\b')
OPEN = re.compile(r'^open\s+(.*)$')
LIMITS = ('LIMITS: Lean core and mathlib are not indexed; constructors, fields, `where` auxiliaries, `mutual` inner names and '
          '`export` are not followed; an `open` not at column 0 is not read; the index is compiler/, l1/, l2/, s3/, '
          'brownfield/Brownfield/.')


def decls_of(text):
    """[(full name, line)] of the declarations in a Lean source, with its namespace stack."""
    out, stack = [], []
    for i, line in enumerate(text.split('\n'), 1):
        m = NS.match(line)
        if m:
            stack.append(m.group(1))
            continue
        if SEC.match(line):
            stack.append(None)
            continue
        if END.match(line):
            if stack:
                stack.pop()
            continue
        m = DECL.match(line)
        if m:
            n = m.group(1)
            if n.startswith('_root_.'):
                out.append((n[len('_root_.'):], i))
            else:
                ns = [p for p in stack if p]
                out.append(('.'.join(ns + [n]), i))
    return out


KEYWORDS = frozenset((
    'theorem lemma def abbrev structure inductive class instance opaque axiom example namespace section end open set_option '
    'variable universe import attribute macro macro_rules syntax notation infix infixl infixr prefix postfix elab elab_rules '
    'deriving mutual private protected noncomputable partial unsafe nonrec scoped local export initialize omit include where '
    'termination_by decreasing_by').split())


def continues_open(line, buf):
    """Row 832: Lean's `open` takes names at a column greater than its own, so an INDENTED line whose first token is a name (or
    a `(` list) continues it, unless the open already ended with `in`. A command keyword, a comment, `@[`, `#…` or a blank line
    ends it."""
    if not line[:1].isspace() or buf.rstrip().endswith(' in'):
        return False
    code = line.split('--')[0].strip()
    if not code:
        return False
    tok = code.split()[0]
    head = tok.split('(')[0]
    return (tok[0] in '(«_' or tok[0].isalpha()) and head not in KEYWORDS


def open_lines(text):
    """The file's lines, with each `open` joined to its continuation lines: while its parentheses do not balance (row 759), and
    while the next line continues it by `continues_open` (row 832). Each joined line has its `--` comment cut."""
    out, buf = [], None
    for line in text.split('\n'):
        code = line.split('--')[0]
        if buf is not None:
            if buf.count('(') > buf.count(')') or continues_open(line, buf):
                buf += ' ' + code.strip()
                continue
            out.append(buf)
            buf = None
        if OPEN.match(line):
            buf = code.rstrip()
            continue
        out.append(line)
    if buf is not None:
        out.append(buf)
    return out


def open_lines_759(text):
    """Row 759's reading, kept as row 832's MUTANT: only an `open` whose parentheses do not balance is joined."""
    out, buf = [], None
    for line in text.split('\n'):
        code = line.split('--')[0]
        if buf is not None:
            buf += ' ' + code.strip()
            if buf.count('(') <= buf.count(')'):
                out.append(buf)
                buf = None
            continue
        if OPEN.match(line) and code.count('(') > code.count(')'):
            buf = code.rstrip()
            continue
        out.append(line)
    if buf is not None:
        out.append(buf)
    return out


def opens_of(text):
    """(whole-opened namespaces, [(namespace, name)] named opens, the file's first namespace)."""
    whole, named, first = [], [], None
    for line in open_lines(text):
        m = NS.match(line)
        if m and first is None:
            first = m.group(1)
        m = OPEN.match(line)
        if not m:
            continue
        body = m.group(1).split('--')[0].strip()
        if body.endswith(' in'):
            body = body[:-3].strip()
        for q, names in re.findall(r'(\S+)\s*\(([^)]*)\)', body):
            named.extend((q, n) for n in names.split())
        rest = re.sub(r'\S+\s*\([^)]*\)', ' ', body)
        rest = re.sub(r'\bhiding\b.*$', ' ', rest)
        whole.extend(w for w in rest.split() if w not in ('scoped',))
    return whole, named, first


def resolve(ns_open, cur):
    """the namespaces an `open X` inside namespace `cur` may name (X itself, and X relative to each enclosing prefix)."""
    parts = cur.split('.') if cur else []
    return {'.'.join(parts[:k] + [ns_open]) for k in range(len(parts) + 1)}


IMPORT = re.compile(r'^import\s+(\S+)')
BASES = ['compiler', 'l1', 'l2', 's3', 'brownfield']


DRY = []


def module_path(m):
    for b in BASES:
        p = os.path.join(ROOT, b, *m.split('.')) + '.lean'
        if os.path.exists(p):
            return p
    for d in DRY:
        p = os.path.join(d, m.split('.')[-1] + '.lean')
        if os.path.exists(p):
            return p
    return None


def closure(text):
    """the repo-relative files the source imports, transitively (Lean core, Std and mathlib are outside the index)."""
    seen, todo, ext = set(), [m.group(1) for m in map(IMPORT.match, text.split('\n')) if m], set()
    while todo:
        m = todo.pop()
        p = module_path(m)
        if p is None:
            ext.add(m.split('.')[0])
            continue
        r = os.path.relpath(p, ROOT)
        if r in seen:
            continue
        seen.add(r)
        for line in open(p, encoding='utf-8', errors='replace'):
            mm = IMPORT.match(line)
            if mm:
                todo.append(mm.group(1))
    return seen, ext


def index():
    idx = {}
    for r in [os.path.join(ROOT, x) for x in ROOTS] + DRY:
        for d, _, fs in os.walk(r):
            if '.lake' in d.split(os.sep):
                continue
            for f in fs:
                if f.endswith('.lean'):
                    p = os.path.join(d, f)
                    for full, line in decls_of(open(p, encoding='utf-8', errors='replace').read()):
                        idx.setdefault(full, []).append((os.path.relpath(p, ROOT), line))
    return idx


def main(argv):
    args = list(argv[1:])
    while '--dry' in args:
        i = args.index('--dry')
        DRY.append(os.path.abspath(args[i + 1]))
        del args[i:i + 2]
    files = [a for a in args if not a.startswith('--')]
    if not files:
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        return 2
    idx = index()
    by_short = {}
    for full in idx:
        ns, _, short = full.rpartition('.')
        by_short.setdefault(short, []).append(ns)
    findings = 0
    for fp in files:
        text = open(fp, encoding='utf-8').read()
        whole, named, cur = opens_of(text)
        cur = cur or ''
        scope, ext = closure(text)
        here_rel = os.path.relpath(os.path.abspath(fp), ROOT)

        def in_scope(full):
            return any(f in scope or f == here_rel for f, _ in idx.get(full, []))
        whole_ns = set()
        for w in whole:
            whole_ns |= resolve(w, cur)
        enclosing = {'.'.join(cur.split('.')[:k]) for k in range(len(cur.split('.')) + 1)} if cur else {''}
        print('%s: namespace %s; opened whole %s; %d named opens; import closure %d indexed files (+ external: %s)'
              % (fp, cur or '(root)', whole, len(named), len(scope), ' '.join(sorted(ext)) or 'none'))
        outside = 0
        for q, n in named:
            qs = resolve(q, cur)
            fulls = lambda ns: (ns + '.' + n) if ns else n
            cand = [ns for ns in by_short.get(n, []) if ns not in qs and (ns in whole_ns or ns in enclosing)]
            outside += sum(1 for ns in cand if not in_scope(fulls(ns)))
            col = sorted(ns for ns in cand if ns in whole_ns and in_scope(fulls(ns)))
            col += sorted(q2 for q2, n2 in named if n2 == n and resolve(q2, cur).isdisjoint(qs))
            sh = sorted(ns for ns in cand if ns in enclosing and in_scope(fulls(ns)))
            for ns in col:
                findings += 1
                print('  COLLIDES  %s (opened from %s) vs %s %s' % (n, q, fulls(ns), idx.get(fulls(ns), [('open', 0)])[0]))
            for ns in sh:
                findings += 1
                print('  SHADOWED  %s (opened from %s) by %s %s' % (n, q, fulls(ns), idx[fulls(ns)][0]))
        print('  %d same-named declaration(s) outside the import closure (not in scope, not findings)' % outside)
        own = decls_of(text)
        here = os.path.relpath(os.path.abspath(fp), ROOT)
        for full, line in own:
            other = [s for s in idx.get(full, []) if s[0] != here]
            if other:
                findings += 1
                print('  REDECLARED  %s (:%d) also at %s' % (full, line, other))
        print('  named opens %d, declarations %d, findings so far %d' % (len(named), len(own), findings))
    print('open_census: %d finding(s) over %d file(s); index %d declarations. %s' % (findings, len(files), len(idx), LIMITS))
    return 1 if findings else 0


PLANT = ('import Brownfield.Item5J\n\nnamespace Brownfield.ZZT\nopen VIRC\n%s\nend Brownfield.ZZT\n')
PLANT_CONT = ('import Brownfield.Item5J\n\nnamespace Brownfield.ZZT\nopen Brownfield.CS (bv32 encW)\nopen VIRL1\n  VIRC\n'
              'end Brownfield.ZZT\n')
PLANT_CMD = ('import Brownfield.Item5J\n\nnamespace Brownfield.ZZT\nopen VIRL1\n  theorem zzt : True := trivial\n'
             'end Brownfield.ZZT\n')


def selftest():
    """Row 759's plant, kept: `encW` opened from Brownfield.CS beside `open VIRC` (the bf-433 shape), on one line (the control)
    and WRAPPED; both must read COLLIDES. Then the old line-by-line reading restored as a MUTANT: the wrapped plant must read 0."""
    import contextlib
    import io
    import tempfile
    global open_lines
    d = tempfile.mkdtemp(prefix='open_census_selftest_')
    one = os.path.join(d, 'PlantOneLine.lean')
    wrapped = os.path.join(d, 'PlantWrapped.lean')
    with open(one, 'x', encoding='utf-8') as f:
        f.write(PLANT % 'open Brownfield.CS (bv32 encW)')
    with open(wrapped, 'x', encoding='utf-8') as f:
        f.write(PLANT % 'open Brownfield.CS (bv32\n  encW)')

    def run(p):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main(['open_census', p])
        return rc, buf.getvalue()
    arms, ok = [], 0
    rc, out = run(one)
    arms.append(('S1 control (one line): COLLIDES encW, rc 1', rc == 1 and 'COLLIDES  encW (opened from Brownfield.CS) vs VIRC.encW' in out))
    rc, out = run(wrapped)
    arms.append(('S2 wrapped: COLLIDES encW, rc 1', rc == 1 and 'COLLIDES  encW (opened from Brownfield.CS) vs VIRC.encW' in out))
    arms.append(('S3 wrapped: no garbage whole open', "opened whole ['VIRC']" in out))
    fixed = open_lines
    open_lines = lambda text: text.split('\n')   # the MUTANT: the reading before row 759
    try:
        rc, out = run(wrapped)
    finally:
        open_lines = fixed
    arms.append(('S4 RED (the old reading restored): the wrapped plant reads 0 findings, rc 0', rc == 0 and '0 finding(s)' in out))
    # Row 832 (found at row 831's pin): a WHOLE open on an indented continuation line (no parentheses), X86WitW4Main's shape.
    cont = os.path.join(d, 'PlantCont.lean')
    cmd = os.path.join(d, 'PlantCmd.lean')
    with open(cont, 'x', encoding='utf-8') as f:
        f.write(PLANT_CONT)
    with open(cmd, 'x', encoding='utf-8') as f:
        f.write(PLANT_CMD)
    rc, out = run(cont)
    arms.append(('S5 continuation (VIRC on the open\'s second line): COLLIDES encW, rc 1',
                 rc == 1 and 'COLLIDES  encW (opened from Brownfield.CS) vs VIRC.encW' in out))
    arms.append(('S6 continuation: opened whole lists both lines', "opened whole ['VIRL1', 'VIRC']" in out))
    rc, out = run(cmd)
    arms.append(('S7 control (an indented command after an open is not an open)', "opened whole ['VIRL1']" in out))
    open_lines = open_lines_759   # row 832's MUTANT: row 759's reading, parentheses only
    try:
        rc, out = run(cont)
    finally:
        open_lines = fixed
    arms.append(('S8 RED (row 759\'s reading restored): the continuation plant reads 0 findings, rc 0',
                 rc == 0 and '0 finding(s)' in out))
    # Row 1095 (found at bf-1465's prebuild): the `end` of a `mutual` block closed the namespace, so SmallRoomAF.lean's `afV`, which stands behind one, was `Brownfield.afV`.
    arms.append(('S9 a declaration behind a mutual block is in the namespace still',
                 decls_of('namespace A\nmutual\ndef f := 1\nend\ndef g := 2\nend A\ndef h := 3\n') == [('A.f', 3), ('A.g', 5), ('h', 7)]))
    mut = os.path.join(d, 'PlantMutual.lean')
    with open(mut, 'x', encoding='utf-8') as f:
        f.write('import Brownfield.SmallRoomAF\n\nnamespace Brownfield.ZZT\nopen Brownfield.SMR (afV run_af)\nend Brownfield.ZZT\n')
    rc, out = run(mut)
    arms.append(('S10 two names from behind a mutual block, opened: 0 findings, rc 0', rc == 0 and ' 0 finding(s)' in out))
    for p in (one, wrapped, cont, cmd, mut):
        os.remove(p)
    os.rmdir(d)
    for label, good in arms:
        ok += good
        print('  %s %s' % ('PASS' if good else 'FAIL', label))
    print('open_census selftest: %d/%d' % (ok, len(arms)))
    return 0 if ok == len(arms) else 1


if __name__ == '__main__':
    sys.exit(selftest() if '--selftest' in sys.argv else main(sys.argv))
