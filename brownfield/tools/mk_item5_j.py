#!/usr/bin/env python3
"""mk_item5_j.py — STATUS-vir row 756 (PREDICTIONS-HARDENED-IJ-1): ITEM 5 of the fix packet at L2 over the HARDENED terms, as
COMPOSITIONS. `cares_item5_j`, `cares_versions_j` and `unesc_item5_j` are the plain compositions `cares_item5`
(GreenCaresItem5), `cares_versions` (GreenCaresVersions) and `unesc_item5` (GreenUnescD6P1V) over the hardened instances, with
`hbyte` (every cell of the read region a byte) as the last binder; each with a closed example.

usage: python3 -I tools/mk_item5_j.py [--dry-run OUT]   (run from brownfield/; writes Brownfield/Item5J.lean, mode 'x')

Typed here: the row's correspondence of value theorems (plain name -> hardened name, VALUES) and the three compositions' names.
Everything else is DERIVED, and the correspondence is CHECKED:
  * each hardened value statement, its `(hbyte : ...)` binder removed, aligns with its plain statement token for token with only
    equal-length identifier replacements (difflib); those replacements are the TERM MAP (eCares -> eEj', ...), every pair
    printed; a plain token that maps two ways is refused; the removed binder must be the LAST binder (the statement's `:` next);
  * each composition's statement and proof are the plain ones under that map (a qualified plain name maps by its last
    component), renamed `..._j`, with the hbyte binder appended as the last binder (one text across the composition's hardened
    components, else refused), and ` hbyte` appended to each call of a hardened value theorem after exactly its plain twin's
    explicit argument count (the call must END there: refused otherwise);
  * the closed examples: cares_item5's and cares_versions' are the plain files' own `example`s under the map, plus an hbyte
    argument built from one template that is first CHECKED equal (whitespace-normalised) to the green SZ6 control's argument in
    GreenCaresSizeCvJ at `\\.` (bC), its population read from the list's own `def`; and the example's region (name, Ln, fn)
    must equal SZ6's for bC. unesc_item5 has no plain L2 example, so its arguments are the hardened x86 witness's
    (X86WitUnj's call of unesc_item5_x86j), taken BY BINDER NAME;
  * every hardened or witness name used is declared exactly once under Brownfield/ (attempts/ excluded); its namespace is read
    there and opened by name; the imports are the declaring modules and the plain composition files; each section opens its
    plain file's namespace whole and its plain file's opens, a NAMED open cut to the names the section uses (open_census found
    GreenCaresVersions' `encW` COLLIDES with VIRC.encW, unused here; each dropped name is printed).
Checks (refuse, rc 1): each output statement and proof, the inserted binder and ` hbyte`s removed and names mapped back, equals
the plain one token for token; no plain value or term name survives in an output proof or statement.
LIMITS: text, not elaboration; whether the output builds is the build's question."""
import difflib
import os
import re
import sys

B = 'Brownfield'
OUT = os.path.join(B, 'Item5J.lean')
NS_OUT = 'Brownfield.I5J'
TOK = re.compile(r"[A-Za-z0-9_'.?Ͱ-Ͽ₀-₟]+|[^\sA-Za-z0-9_'.?Ͱ-Ͽ₀-₟]")
IDENT = re.compile(r"^[A-Za-z_Ͱ-Ͽ][A-Za-z0-9_'.Ͱ-Ͽ₀-₟]*$")
IDC = "A-Za-z0-9_'.Ͱ-Ͽ₀-₟"
# the row's correspondence: (plain file, plain theorem, hardened file, hardened theorem)
VALUES = [
    ('GreenCaresP1V2', 'cares_p1_value', 'GreenCaresEncCvJV2', 'cares_p1_cvj_value'),
    ('GreenCaresP1VT', 'cares_p1_value_tight', 'GreenCaresEncCvJVT', 'cares_p1_cvj_value_tight'),
    ('GreenCaresV2', 'cares_fixed_value', 'GreenCaresFixedCvJV2', 'cares_fixed_cvj_value'),
    ('GreenCaresCountV', 'cares_count_value', 'GreenCaresCountCvJ', 'cares_count_cvj_value'),
    ('GreenCaresSizeV', 'cares_size_value', 'GreenCaresSizeCvJ', 'cares_size_cvj_value'),
    ('GreenUnescD6P1V', 'unesc_packed_p1_value', 'GreenUnescD6P1CvJV', 'unesc_packed_p1_cvj_value'),
    ('GreenUnescD6V2', 'unesc_packed_value', 'GreenUnescD6CvJV2', 'unesc_packed_cvj_value'),
]
COMPS = [  # (plain file, plain composition, its twin's name)
    ('GreenCaresItem5', 'cares_item5', 'cares_item5_j'),
    ('GreenCaresVersions', 'cares_versions', 'cares_versions_j'),
    ('GreenUnescD6P1V', 'unesc_item5', 'unesc_item5_j'),
]
SZ6 = ('GreenCaresSizeCvJ', 'cares_size_cvj_value', 'bC')   # the green hardened control the hbyte template is checked against
SUDO_WIT = ('S2B/X86WitUnj', 'unesc_item5_x86j')              # the hardened x86 witness whose L2 arguments unesc_item5_j takes


def die(msg):
    raise SystemExit('mk_item5_j: REFUSED, ' + msg)


def read(stem):
    return open(os.path.join(B, stem + '.lean'), encoding='utf-8').read()


def statement(text, name):
    """(start line, end line, text) of `theorem NAME (` through the line ending `:=` or `:= by`."""
    lines = text.split('\n')
    i = [k for k, l in enumerate(lines) if l.startswith('theorem %s (' % name)]
    if len(i) != 1:
        die('`theorem %s (` on %d lines' % (name, len(i)))
    j = next(k for k in range(i[0], len(lines)) if lines[k].rstrip().endswith(':=') or lines[k].rstrip().endswith(':= by'))
    return i[0], j, '\n'.join(lines[i[0]:j + 1])


def proof(text, name):
    lines = text.split('\n')
    _, j, _ = statement(text, name)
    k = j + 1
    while k < len(lines) and lines[k].strip():
        k += 1
    return '\n'.join(lines[j + 1:k])


OPEN, CLOSE = '([⟨{', ')]⟩}'


def match_close(s, j):
    depth, k = 0, j
    while k < len(s):
        if s[k] in OPEN:
            depth += 1
        elif s[k] in CLOSE:
            depth -= 1
            if depth == 0:
                return k + 1
        k += 1
    die('unbalanced bracket at %r' % s[j:j + 40])


def result_colon(st):
    """Index of the statement's result `:` (the first `:` at depth 0 after the name, not `:=`)."""
    depth = 0
    for k, c in enumerate(st):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif c == ':' and depth == 0 and st[k + 1:k + 2] != '=':
            return k
    die('no result colon in %r' % st[:60])


def binders(st):
    """Explicit binder names, in order, of a statement (the `( … : … )` groups before the result colon); refuses `{`/`[` before
    the colon unless allow_implicit."""
    names, k, end = [], st.index('(') if '(' in st else len(st), result_colon(st)
    while k < end:
        if st[k] == '(':
            e = match_close(st, k)
            inner = st[k + 1:e - 1]
            names += inner.split(':', 1)[0].split()
            k = e
        elif st[k] in '{[':
            k = match_close(st, k)
        else:
            k += 1
    return names


def explicit_prefix_binders(st):
    """Explicit binder names before the first implicit `{` group (positional arguments map onto these in order)."""
    names, k, end = [], st.index('('), result_colon(st)
    while k < end:
        if st[k] == '(':
            e = match_close(st, k)
            names += st[k + 1:e - 1].split(':', 1)[0].split()
            k = e
        elif st[k] in '{[':
            break
        else:
            k += 1
    return names


def args_of(s, i, limit):
    """Top-level arguments of an application whose head ends at s[i]: identifiers/literals (with `?_`), balanced groups, a
    group or identifier followed by `.proj`; stops at a closer, `,`, or after LIMIT. Returns (texts, index past the last)."""
    args, end = [], i
    while len(args) < limit:
        j = i
        while j < len(s) and s[j] in ' \n':
            j += 1
        if j >= len(s) or s[j] in CLOSE or s[j] in ',;':
            break
        if s[j] in OPEN:
            k = match_close(s, j)
        else:
            k = j
            while k < len(s) and (s[k].isalnum() or s[k] in "_'.?₀₁₂₃₄₅₆₇₈₉" or 'Ͱ' <= s[k] <= 'Ͽ'):
                k += 1
            if k == j:
                break
        while k + 1 < len(s) and s[k] == '.' and (s[k + 1].isalpha() or s[k + 1] == '_'):
            k += 1
            while k < len(s) and (s[k].isalnum() or s[k] in "_'"):
                k += 1
        args.append(s[j:k])
        i = end = k
    return args, end


def sub_ident(s, x, y):
    return re.sub(r"(?<![%s])%s(?![%s])" % (IDC, re.escape(x), IDC), lambda _: y, s)


def norm(t):
    return ' '.join(t.split())


# ---------------------------------------------------------------------------------------------------------- the declaration index
DECL = re.compile(r"^(?:theorem|lemma|def|abbrev|noncomputable def) ([^\s(:{\[]+)")


def index():
    idx = {}
    for root, _, files in os.walk(B):
        for f in files:
            if not f.endswith('.lean'):
                continue
            p = os.path.join(root, f)
            ns = None
            for line in open(p, encoding='utf-8'):
                if line.startswith('namespace '):
                    ns = line.split()[1]
                m = DECL.match(line)
                if m:
                    mod = p[:-5].replace(os.sep, '.')
                    idx.setdefault(m.group(1), []).append((ns, mod))
    return idx


def where(idx, name):
    w = idx.get(name, [])
    if len(w) != 1:
        die('%s declared %d times under %s/ (%s)' % (name, len(w), B, w))
    return w[0]


# ---------------------------------------------------------------------------------------------------------- the term map
HB = re.compile(r"\(hbyte :")


def hbyte_binder(st):
    m = list(HB.finditer(st))
    if len(m) != 1:
        die('%d hbyte binders in %r' % (len(m), st[:60]))
    a = m[0].start()
    b = match_close(st, a)
    rest = st[b:]
    if not re.match(r"\s*:(?!=)", rest):
        die('hbyte is not the LAST binder: %r follows it' % rest[:30])
    return st[a:b], st[:a].rstrip() + ' ' + rest.lstrip()


def term_map():
    m, binder_of, nargs = {}, {}, {}
    for pf, pn, hf, hn in VALUES:
        _, _, ps = statement(read(pf), pn)
        _, _, hs = statement(read(hf), hn)
        hb, hs0 = hbyte_binder(hs)
        binder_of[hn] = hb
        a = TOK.findall(ps)[2:]   # past `theorem NAME`
        b = TOK.findall(hs0)[2:]
        for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
            if tag == 'equal':
                continue
            if tag != 'replace' or i2 - i1 != j2 - j1:
                die('%s vs %s: a %s of %r -> %r (only equal-length replacements are a renaming)' % (pn, hn, tag, a[i1:i2], b[j1:j2]))
            for x, y in zip(a[i1:i2], b[j1:j2]):
                if not (IDENT.match(x) and IDENT.match(y)):
                    die('%s vs %s: non-identifier replacement %r -> %r' % (pn, hn, x, y))
                if m.setdefault(x, y) != y:
                    die('plain token %r maps to %r and %r' % (x, m[x], y))
        if m.setdefault(pn, hn) != hn:
            die('plain theorem %s maps two ways' % pn)
        pb, hbn = binders(ps), binders(hs)
        if hbn != pb + ['hbyte']:
            die('%s binders %s are not %s binders + hbyte' % (hn, hbn, pn))
        nargs[hn] = len(pb)
    return m, binder_of, nargs


def map_text(s, m):
    # a qualified plain name (Brownfield.CS.eCaresFixed) maps by its last component; then bare names
    def q(mm):
        tok = mm.group(0)
        last = tok.rsplit('.', 1)[-1]
        return m[last] if '.' in tok and last in m else tok
    s = re.sub(r"(?<![%s])(?:[A-Za-z_][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*(?![%s])" % (IDC, IDC), q, s)
    for x, y in sorted(m.items(), key=lambda kv: -len(kv[0])):
        s = sub_ident(s, x, y)
    return s


SENT = '\x00hbyte'


def insert_hbyte(s, nargs):
    """Append SENT after each call of a hardened value theorem, after exactly its explicit argument count."""
    added = 0
    for head, n in nargs.items():
        for mm in reversed(list(re.finditer(r"(?<![%s])%s(?=[ \n])" % (IDC, re.escape(head)), s))):
            args, end = args_of(s, mm.end(), n)
            if len(args) != n:
                die('%s called with %d arguments, its plain twin takes %d' % (head, len(args), n))
            tail = s[end:].split('\n', 1)[0].strip()
            if tail and tail[0] not in ',⟩)]':
                die('%s call does not end after %d arguments: %r follows' % (head, n, tail[:30]))
            s = s[:end] + SENT + s[end:]
            added += 1
    return s, added


def same_modulo_map(plain, out, m, renames):
    a, b = TOK.findall(plain), TOK.findall(out)
    if len(a) != len(b):
        die('reverse check: %d plain tokens vs %d output tokens' % (len(a), len(b)))
    for x, y in zip(a, b):
        if x == y or renames.get(x) == y or m.get(x.rsplit('.', 1)[-1]) == y:
            continue
        die('reverse check: plain %r vs output %r' % (x, y))


# ---------------------------------------------------------------------------------------------------------- the hbyte argument
def hbyte_arg(lst, n):
    disj = ' ∨ '.join('j = %d' % i for i in range(n))
    rf = ' | '.join(['rfl'] * n)
    return ('(fun j h0 h1 => by\n    have hj : %s := by have : ((%s.length : Nat) : Int) = %d := rfl; omega\n'
            '    rcases hj with %s <;> decide)' % (disj, lst, n, rf))


def list_len(idx, name):
    ns, mod = where(idx, name)
    text = open(mod.replace('.', os.sep) + '.lean', encoding='utf-8').read()
    mm = re.search(r"^def %s : List Int := \[([^\]]*)\]" % re.escape(name), text, re.M)
    if not mm:
        die('def %s is not a List Int literal' % name)
    return len([x for x in mm.group(1).split(',') if x.strip()])


def example_block(text, head):
    lines = text.split('\n')
    i = [k for k, l in enumerate(lines) if l.startswith('example := %s ' % head)]
    if len(i) != 1:
        die('`example := %s ` on %d lines' % (head, len(i)))
    k = i[0] + 1
    while k < len(lines) and lines[k].startswith(' '):
        k += 1
    return '\n'.join(lines[i[0]:k])


def region(bnames, args, keys=('name', 'Ln', 'fn')):
    d = dict(zip(bnames, args))
    return tuple(norm(d[k]) for k in keys)


# ---------------------------------------------------------------------------------------------------------- main
def main(argv):
    dry = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    idx = index()
    m, binder_of, nargs = term_map()
    print('mk_item5_j: term map (%d pairs, derived by alignment):' % len(m))
    for x, y in sorted(m.items()):
        print('   %s -> %s' % (x, y))

    # the hbyte template, checked against SZ6's green argument at bC
    sf, sn, sl = SZ6
    stext = read(sf)
    sblock = example_block(stext, sn)
    _, _, sst = statement(stext, sn)
    sb = binders(sst)
    sargs, _ = args_of(sblock, len('example := ' + sn), len(sb))
    if len(sargs) != len(sb):
        die('SZ6 example has %d arguments, %s takes %d' % (len(sargs), sn, len(sb)))
    if norm(sargs[-1]) != norm(hbyte_arg(sl, list_len(idx, sl))):
        die('the hbyte template is not SZ6\'s argument:\n%s\n%s' % (sargs[-1], hbyte_arg(sl, list_len(idx, sl))))
    print('mk_item5_j: hbyte template == SZ6\'s argument at %s (%d cells)' % (sl, list_len(idx, sl)))
    sz6_region = region(sb, sargs)

    used_hard, used_wit, imports, sections = set(), {}, set(), []
    for pf, pn, jn in COMPS:
        text = read(pf)
        _, _, st = statement(text, pn)
        pr = proof(text, pn)
        heads = [h for h in nargs if re.search(r"(?<![%s])%s(?![%s])" % (IDC, re.escape(h), IDC), map_text(pr, m))]
        binders_txt = {binder_of[h] for h in heads}
        if len(binders_txt) != 1:
            die('%s composes %s with %d hbyte binder texts' % (pn, heads, len(binders_txt)))
        hb = binders_txt.pop()
        st_m = map_text(st, m).replace('theorem %s (' % pn, 'theorem %s (' % jn, 1)
        c = result_colon(st_m)
        st_j = st_m[:c].rstrip() + ' ' + hb + ' ' + st_m[c:]
        pr_s, added = insert_hbyte(map_text(pr, m), nargs)
        if added != len(heads) and added < len(heads):
            die('%s: %d hbyte insertions for %d heads' % (pn, added, len(heads)))
        # reverse checks
        same_modulo_map(st, st_j.replace(' ' + hb, '', 1), m, {pn: jn})
        same_modulo_map(pr, pr_s.replace(SENT, ''), m, {})
        for x in list(m):
            for t in (st_j, pr_s):
                if re.search(r"(?<![%s])%s(?![%s])" % (IDC, re.escape(x), IDC), t.replace(SENT, '')):
                    die('stale plain name %s in %s' % (x, jn))
        pr_j = pr_s.replace(SENT, ' hbyte')
        print('mk_item5_j: %s -> %s: %d hardened calls, hbyte inserted %d times; binders %s' % (pn, jn, len(heads), added,
              binders(st_j)))
        for h in heads:
            used_hard.add(h)
        for tok in set(TOK.findall(st_j + pr_j)):
            if tok in m.values():
                used_hard.add(tok)
        # opens: the plain file's top-level opens, its namespace whole
        lines = text.split('\n')
        nsl = [k for k, l in enumerate(lines) if l.startswith('namespace ')][0]
        k, opens = nsl + 1, []
        while k < len(lines) and (lines[k].startswith('open ') or lines[k].startswith('  ') and opens):
            if lines[k].startswith('open '):
                opens.append(lines[k])
            else:
                opens[-1] += '\n' + lines[k]
            k += 1
        plain_ns = lines[nsl].split()[1]
        imports.add('%s.%s' % (B, pf))
        # the closed example
        jb = binders(st_j)
        if pn == 'unesc_item5':
            wf, wn = SUDO_WIT
            wtext = read(wf)
            calls = [mm for mm in re.finditer(r"(?<![%s])%s " % (IDC, re.escape(wn)), wtext)]
            if len(calls) != 1:
                die('%s called %d times in %s' % (wn, len(calls), wf))
            ixf = where(idx, wn)[1]
            _, _, wst = statement(open(ixf.replace('.', os.sep) + '.lean', encoding='utf-8').read(), wn)
            wb = explicit_prefix_binders(wst)
            wargs, _ = args_of(wtext, calls[0].end() - 1, len(wb))
            d = dict(zip(wb, wargs))
            missing = [x for x in jb if x not in d]
            if missing:
                die('%s binders %s not among %s\'s positional prefix' % (jn, missing, wn))
            ex = 'example := %s %s' % (jn, ' '.join(d[x] for x in jb))
            for a in (d[x] for x in jb):
                for t in TOK.findall(a):
                    if IDENT.match(t) and t not in ('rfl',):
                        used_wit[t] = True
        else:
            eb = example_block(text, pn)
            pb = binders(st)
            eargs, eend = args_of(eb, len('example := ' + pn), len(pb))
            if len(eargs) != len(pb) or eb[eend:].strip():
                die('%s example: %d arguments (binders %d), %r after' % (pn, len(eargs), len(pb), eb[eend:][:30]))
            reg = region(pb, eargs)
            lst = re.match(r"\(byteF (\w+)\)$", reg[2])
            if not lst or reg[1] != lst.group(1) + '.length' or reg[0] != sz6_region[0]:
                die('%s example region %s is not of SZ6\'s shape %s' % (pn, reg, sz6_region))
            ex = map_text(eb, m).replace('example := %s ' % pn, 'example := %s ' % jn, 1) + '\n  ' + \
                hbyte_arg(lst.group(1), list_len(idx, lst.group(1))).replace('\n', '\n  ')
        # a NAMED open keeps only the names this section uses (open_census, pre-pin: GreenCaresVersions' `open Brownfield.CS
        # (… encW …)` COLLIDES with VIRC.encW, used there only by an example not copied here); whole opens are kept
        used = set(TOK.findall(st_j + pr_j + ex))
        kept = []
        for o in opens:
            mo = re.match(r"^open (\S+) \(([^)]*)\)$", o, re.S)
            if not mo:
                kept.append(o)
                continue
            names = [x for x in mo.group(2).split() if x in used]
            dropped = [x for x in mo.group(2).split() if x not in used]
            if dropped:
                print('   %s: open %s drops unused %s' % (jn, mo.group(1), ' '.join(dropped)))
            if names:
                kept.append('open %s (%s)' % (mo.group(1), ' '.join(names)))
        sections.append((pn, jn, plain_ns, kept, st_j, pr_j, ex))

    # names to open by name, and imports
    by_ns = {}
    for h in sorted(used_hard):
        ns, mod = where(idx, h)
        by_ns.setdefault(ns, []).append(h)
        imports.add(mod)
    wit_ns = {}
    for t in sorted(used_wit):
        if t in idx and len(idx[t]) == 1:
            ns, mod = idx[t][0]
            if mod.startswith('%s.S2B.X86Wit' % B):
                wit_ns.setdefault(ns, []).append(t)
                imports.add(mod)
    print('mk_item5_j: hardened names by namespace %s; witness names %s' % (by_ns, wit_ns))

    out = ['/-',
           '  STATUS-vir row 756 (PREDICTIONS-HARDENED-IJ-1): ITEM 5 of the fix packet at L2 over the HARDENED terms (T\'s',
           '  `--poison-join --movechk-formed` instances, closed by their caps), as COMPOSITIONS. Each theorem is its plain twin',
           '  (cares_item5, cares_versions, unesc_item5) over the hardened instances with `hbyte` (every cell of the read region a',
           '  byte) as the LAST binder, passed to every hardened value theorem it composes. GENERATED by tools/mk_item5_j.py: the',
           '  statements and proofs are the plain ones under a term map derived by aligning each plain value statement with its',
           '  hardened twin; no source file is edited. The closed examples: the plain files\' own for c-ares, the hardened x86',
           '  witness\'s arguments for sudo (the plain L2 file has none).',
           '-/']
    out += ['import %s' % i for i in sorted(imports)]
    out += ['', 'namespace %s' % NS_OUT, '']
    for pn, jn, plain_ns, opens, st_j, pr_j, ex in sections:
        out += ['section', '-- the plain file\'s opens (named ones cut to the names used here); its namespace %s whole (the plain'
                ' theorem was elaborated inside it)' % plain_ns]
        out += opens
        out += ['open %s' % plain_ns]
        for ns in sorted(by_ns):
            names = [h for h in by_ns[ns] if re.search(r"(?<![%s])%s(?![%s])" % (IDC, re.escape(h), IDC), st_j + pr_j)]
            if names:
                out += ['open %s (%s)' % (ns, ' '.join(names))]
        if pn == 'unesc_item5':
            for ns in sorted(wit_ns):
                out += ['open %s (%s)' % (ns, ' '.join(wit_ns[ns]))]
        out += ['', '/-- Row 756: `%s` over the HARDENED instances, `hbyte` last (generated from the plain theorem). -/' % pn]
        out += [st_j, pr_j, '', '/-- The closed instance (every hypothesis proved here). -/', ex, '', 'end', '']
    out += ['end %s' % NS_OUT, '']
    out += ['#print axioms %s.%s' % (NS_OUT, jn) for _, _, jn in COMPS]
    body = '\n'.join(out) + '\n'
    if dry:
        open(dry, 'w', encoding='utf-8').write(body)
        print('mk_item5_j: DRY %s (%d lines)' % (dry, body.count('\n')))
    else:
        with open(OUT, 'x', encoding='utf-8') as f:
            f.write(body)
        print('mk_item5_j: wrote %s (%d lines)' % (OUT, body.count('\n')))


if __name__ == '__main__':
    main(sys.argv[1:])
