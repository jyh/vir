#!/usr/bin/env python3
"""mk_s2b_thin.py — STATUS-vir row 578 (PREDICTIONS-S2B-THIN): the THIN B chain, written from the ORIGINALS, never by hand.

usage: python3 -I tools/mk_s2b_thin.py --plan     (run from brownfield/; prints the classification, writes nothing)
       python3 -I tools/mk_s2b_thin.py            (writes Brownfield/S2B/<name>T.lean, opened 'x': the outputs must not exist)

The fat chain (mk_s2b_chain.py, mk_s2b_probe.py) re-declares every name of compiler/VIRC/{Sim2,S2,NoOvf,Compose,NoOvfSrc} in
namespace VIRC, so no file can import it beside S3 (which imports the originals). The thin chain keeps ONLY the declarations
whose meaning changes under TypingB, in namespace VIRC.B, and imports the originals for everything else:

  1. The originals get the fat chain's renames (the three judgements to TypingB's, inferA_sound/inferT_sound to InferB's), by
     exact str.replace. SELF-CHECK: the renamed original must equal the committed fat file's body (its header and its
     `#print axioms` line stripped), or the generator refuses: the thin chain is then exactly a subset of the fat chain.
  2. KEPT = the least set closed under: a def/inductive/structure/abbrev whose WHOLE text names a seed or a kept name; a
     theorem whose STATEMENT (the text before its depth-0 `:=` or its first `|` arm) names a seed or a kept name; every member
     of a `mutual` block one of whose members is kept. Seeds: HasTypeB, HasTypeAB, HasTypeLB, inferA_soundB, inferT_soundB.
     A theorem whose statement names only shared constants is imported: its original has the same statement.
     "Names" is by identifier token: the decl's full name within VIRC (e.g. `SRel`, `VRel.transport`) or `VIRC.<full>`.
  3. Output: the original file with every non-kept declaration (and its docstring) deleted, an emptied `mutual` block
     deleted, `namespace VIRC`/`end VIRC` -> `namespace VIRC.B`/`end VIRC.B`, explicit `VIRC.<kept>` -> `VIRC.B.<kept>`,
     imports: the original's own, plus `import VIRC.<name>` (the original itself), plus the thin predecessor for each chain
     import, plus (Sim2T) Brownfield.S2B.InferB. Lean resolves a short name innermost-namespace first
     (Lean/ResolveName.lean:146-150 at v4.32.0-rc1), so inside VIRC.B a kept `SRel` shadows VIRC.SRel and every other name
     reaches VIRC.<name> as before, ahead of the `open`s.
  4. FLAGS (printed, never repaired): the places where (3)'s shadowing argument does NOT carry, each a predicted error site:
     F1 a kept decl `X.y` whose prefix X is not kept: its body loses the namespace VIRC.X (it is now VIRC.B.X);
     F2 a kept-text dot use `.y` where a kept decl is named `X.y` with X not kept: `h.y` on `h : VIRC.X` reaches the original.
It REFUSES on: a self-check mismatch, a mutual block with a kept and a non-kept member after closure (cannot happen by (2);
checked), an unparsed column-0 line outside a comment, a surviving old judgement name.
"""
import os
import re
import sys

NAMES = [('HasTypeA₂', 'HasTypeAB'), ('HasTypeL₂', 'HasTypeLB'), ('HasType₂', 'HasTypeB'),
         ('inferA_sound', 'inferA_soundB'), ('inferT_sound', 'inferT_soundB')]
SEEDS = ['HasTypeB', 'HasTypeAB', 'HasTypeLB', 'inferA_soundB', 'inferT_soundB']
FILES = ['Sim2', 'S2', 'NoOvf', 'Compose', 'NoOvfSrc']          # chain order
TOPS = {'S2': 's2_converse', 'NoOvf': 's2_refines_noovf', 'Compose': 'compile_converse', 'NoOvfSrc': 'compile_refines_noovf'}
FAT = {'Sim2': 'Sim2B', 'S2': 'S2B', 'NoOvf': 'NoOvfB', 'Compose': 'ComposeB', 'NoOvfSrc': 'NoOvfSrcB'}
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable |partial )*)'
                  r'(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s(:{\[⦃]+)')
CMD = re.compile(r'^(import|namespace|end|section|open|variable|mutual|set_option|universe|#)\b')
IDCH = r"[\w'.!?₀-₉]"            # a Lean identifier character, '.' included (so `VRel.transport` is one token)


def rename(s):
    for a, b in NAMES:
        s = s.replace(a, b)
    for a, b in NAMES:
        left = s.count(a) - (s.count(b) if a in b else 0)
        if left:
            raise SystemExit('old name %s survives %d times' % (a, left))
    return s


def split_items(text, fname):
    """Top-level items: each starts at a column-0 line outside a block comment. Returns [(kind, name, text)]."""
    lines = text.split('\n')
    starts, depth = [], 0
    for i, ln in enumerate(lines):
        if depth == 0 and ln and not ln[0].isspace():
            starts.append(i)
        j = 0
        while j < len(ln):                      # block-comment depth (nested), line comments skipped
            if depth == 0 and ln.startswith('--', j):
                break
            if ln.startswith('/-', j):
                depth += 1
                j += 2
            elif depth > 0 and ln.startswith('-/', j):
                depth -= 1
                j += 2
            else:
                j += 1
    if depth:
        raise SystemExit('%s: unterminated block comment' % fname)
    items = []
    for k, i in enumerate(starts):
        end = starts[k + 1] if k + 1 < len(starts) else len(lines)
        t = '\n'.join(lines[i:end]) + ('\n' if end < len(lines) else '')
        head = lines[i]
        m = DECL.match(head)
        if m:
            items.append(('decl:' + m.group(2), m.group(3), t))
        elif head.startswith('/--'):
            items.append(('doc', None, t))
        elif head.startswith('/-'):
            items.append(('comment', None, t))
        elif CMD.match(head):
            items.append(('cmd', head.split()[0], t))
        else:
            raise SystemExit('%s:%d: unparsed column-0 line: %r' % (fname, i + 1, head[:60]))
    if not text.endswith('\n') and items:
        pass
    return items


def statement(t, name):
    """A theorem's statement: from after its name to the first depth-0 `:=`, or the first line whose first token is `|`."""
    i = t.index(name) + len(name)
    depth, j = 0, i
    opens, closes = '([{⟨⦃', ')]}⟩⦄'
    while j < len(t):
        c = t[j]
        if t.startswith('--', j):
            j = t.find('\n', j)
            if j < 0:
                break
            continue
        if c in opens:
            depth += 1
        elif c in closes:
            depth -= 1
        elif depth == 0 and t.startswith(':=', j):
            return t[i:j]
        elif depth == 0 and c == '\n' and t[j + 1:].lstrip(' ').startswith('|'):
            return t[i:j]
        j += 1
    return t[i:]


def strip_comments(t):
    """Remove block comments (nested; docstrings included) and line comments, so a name in prose never counts."""
    out, depth, j = [], 0, 0
    while j < len(t):
        if depth == 0 and t.startswith('--', j):
            k = t.find('\n', j)
            j = len(t) if k < 0 else k
            continue
        if t.startswith('/-', j):
            depth += 1
            j += 2
            continue
        if depth > 0 and t.startswith('-/', j):
            depth -= 1
            j += 2
            continue
        if depth == 0:
            out.append(t[j])
        j += 1
    return ''.join(out)


def mentions(text, full):
    """Does `text` name the decl whose full name within VIRC is `full`, as a token or as VIRC.<full>?"""
    pat = r"(?<!" + IDCH + r")(?:VIRC\.)?" + re.escape(full) + r"(?!" + IDCH + r")"
    return re.search(pat, text) is not None


def ns_prefixes(items):
    """Track the namespace (within VIRC) at each decl, to form its full name. Returns [(item, full or None)]."""
    out, stack = [], []
    for kind, name, t in items:
        full = None
        if kind == 'cmd' and name == 'namespace':
            stack.append(t.split()[1])
        elif kind == 'cmd' and name == 'end' and len(t.split()) > 1 and stack and t.split()[1] == stack[-1]:
            stack.pop()
        elif kind.startswith('decl:'):
            inner = [s for s in stack if s != 'VIRC']
            full = '.'.join(inner + [name])
        out.append((kind, name, t, full))
    return out


def group(items):
    """Group into units: a docstring joins the decl after it; a `mutual` block (to its bare `end`) is one unit."""
    units, i = [], 0
    while i < len(items):
        kind, name, t, full = items[i]
        if kind == 'cmd' and name == 'mutual':
            j, members, txt = i + 1, [], t
            while not (items[j][0] == 'cmd' and items[j][1] == 'end' and items[j][2].split() == ['end']):
                if items[j][3]:
                    members.append(items[j])
                txt += items[j][2]
                j += 1
            txt += items[j][2]
            units.append(('mutual', members, txt))
            i = j + 1
        elif kind == 'doc' and i + 1 < len(items) and items[i + 1][0].startswith('decl:'):
            nk, nn, nt, nf = items[i + 1]
            units.append(('decl', [(nk, nn, t + nt, nf)], t + nt))
            i += 2
        elif kind.startswith('decl:'):
            units.append(('decl', [items[i]], t))
            i += 1
        else:
            units.append(('other', [items[i]], t))
            i += 1
    return units


def main():
    plan = '--plan' in sys.argv
    units_by_file, decls = {}, []          # decls: (file, kind, full, text, unit_index)
    for f in FILES:
        src = rename(open('../compiler/VIRC/%s.lean' % f, encoding='utf-8').read())
        fat = open('Brownfield/S2B/%s.lean' % FAT[f], encoding='utf-8').read()
        body = re.sub(r'\A/- GENERATED.*?-/\n', '', fat, count=1, flags=re.S)
        body = re.sub(r'\n#print axioms [^\n]*\n\Z', '\n', body)
        # the fat chain re-pointed chain imports and (Sim2B) added InferB: compare with import lines removed
        strip = lambda s: '\n'.join(l for l in s.split('\n') if not l.startswith('import ')).rstrip('\n')
        if strip(src) != strip(body):
            a, b = strip(src).split('\n'), strip(body).split('\n')
            k = next((n for n in range(min(len(a), len(b))) if a[n] != b[n]), min(len(a), len(b)))
            raise SystemExit('SELF-CHECK %s: renamed original != %s.lean body at line %d:\n  orig %r\n  fat  %r'
                             % (f, FAT[f], k + 1, a[k] if k < len(a) else None, b[k] if k < len(b) else None))
        units = group(ns_prefixes(split_items(src, f)))
        units_by_file[f] = (src, units)
        for ui, (uk, members, t) in enumerate(units):
            for kind, name, mt, full in members:
                if full is not None:
                    decls.append((f, kind, full, mt, ui))
    print('SELF-CHECK: each renamed original == its fat file body (imports aside): %d of %d' % (len(FILES), len(FILES)))
    fulls = [d[2] for d in decls]
    dup = sorted({x for x in fulls if fulls.count(x) > 1})
    if dup:
        raise SystemExit('duplicate full names across the chain: %s' % dup)
    kept, why = set(), {}

    def needs(kind, full, t):
        t = strip_comments(t)
        probe = statement(t, full.split('.')[-1]) if kind in ('decl:theorem', 'decl:lemma') else t
        for s in SEEDS:
            if mentions(probe, s):
                return s
        for k in sorted(kept):
            if k != full and mentions(probe, k):
                return k
        return None

    changed = True
    while changed:
        changed = False
        for f, kind, full, t, ui in decls:
            if full not in kept:
                r = needs(kind, full, t)
                if r:
                    kept.add(full)
                    why[full] = ('statement names ' if kind in ('decl:theorem', 'decl:lemma') else 'text names ') + r
                    changed = True
        for f in FILES:                       # a mutual block is all-or-nothing
            for uk, members, t in units_by_file[f][1]:
                if uk == 'mutual' and any(m[3] in kept for m in members):
                    for m in members:
                        if m[3] not in kept:
                            kept.add(m[3])
                            why[m[3]] = 'MUTUAL with ' + ', '.join(x[3] for x in members if x[3] in kept and x[3] != m[3])
                            changed = True
    # --plant NAME (plan only): force NAME into KEPT before the flags, so F1/F2 are shown able to fire (a control, never a run)
    if '--plant' in sys.argv:
        if not plan:
            raise SystemExit('--plant is a control: --plan only')
        p = sys.argv[sys.argv.index('--plant') + 1]
        if p not in fulls:
            raise SystemExit('--plant %s: no such decl' % p)
        kept.add(p)
        why[p] = 'PLANTED'
    # flags
    f1, f2 = [], []
    keptd = [d for d in decls if d[2] in kept]
    for f, kind, full, t, ui in keptd:
        if '.' in full and full.rsplit('.', 1)[0] not in kept:
            f1.append((f, full))
    loose = {k.rsplit('.', 1)[1]: k for k in kept if '.' in k and k.rsplit('.', 1)[0] not in kept}
    for f, kind, full, t, ui in keptd:
        for short, k in loose.items():
            n = len(re.findall(r"(?<=[\w'?!₀-₉)\]])\." + re.escape(short) + r"(?!" + IDCH + r")", t))
            if n:
                f2.append((f, full, k, n))
    # report
    tot = [0, 0, 0, 0, 0]
    for f in FILES:
        ds = [d for d in decls if d[0] == f]
        th = [d for d in ds if d[1] in ('decl:theorem', 'decl:lemma')]
        kt = [d for d in th if d[2] in kept]
        kd = [d for d in ds if d[1] not in ('decl:theorem', 'decl:lemma') and d[2] in kept]
        nb = sum(len(d[3].encode()) for d in ds if d[2] in kept)
        print('%-9s decls=%3d theorems=%3d kept-theorems=%3d defs=%2d kept-defs=%2d kept-bytes=%6d'
              % (f, len(ds), len(th), len(kt), len(ds) - len(th), len(kd), nb))
        for x, v in zip(range(5), (len(ds), len(th), len(kt), len(kd), nb)):
            tot[x] += v
        for d in ds:
            if d[2] in kept:
                print('    KEEP %-9s %-18s %s' % (d[1][5:], d[2], why[d[2]]))
    print('TOTAL decls=%d theorems=%d kept-theorems=%d kept-defs=%d kept-bytes=%d' % tuple(tot))
    if '--all' in sys.argv:                       # one line per declaration, for tools/thin_census_cmp.py
        for d in decls:
            print('ALL %s %s %s %d' % (d[0], d[1][5:], d[2], 1 if d[2] in kept else 0))
    print('F1 (kept X.y, X not kept: namespace VIRC.X lost in its body): %d' % len(f1))
    for x in f1:
        print('    F1 %s %s' % x)
    print('F2 (dot use .y of a kept X.y, X not kept: resolves to the original): %d site-files' % len(f2))
    for x in f2:
        print('    F2 %s in %s: .%s (%s) x%d' % (x[0], x[1], x[2].rsplit('.', 1)[1], x[2], x[3]))
    if plan:
        return 0
    # write
    for f in FILES:
        src, units = units_by_file[f]
        out = []
        for uk, members, t in units:
            if uk == 'other':
                kind, name, _, _ = members[0]
                if kind == 'cmd' and name == 'namespace' and t.split()[:2] == ['namespace', 'VIRC']:
                    t = t.replace('namespace VIRC', 'namespace VIRC.B', 1)
                elif kind == 'cmd' and name == 'end' and t.split()[:2] == ['end', 'VIRC']:
                    t = t.replace('end VIRC', 'end VIRC.B', 1)
                elif kind == 'cmd' and name == 'import':
                    c = t.split()[1]
                    extra = ''
                    if c.startswith('VIRC.') and c[5:] in FILES:
                        extra = 'import Brownfield.S2B.%sT\n' % c[5:]
                    t = t + extra
                out.append(t)
            elif any(m[3] in kept for m in members):
                if uk == 'mutual' and not all(m[3] in kept for m in members):
                    raise SystemExit('%s: mutual block partly kept' % f)
                out.append(t)
        s = ''.join(out)
        n_q = 0
        for k in sorted(kept, key=len, reverse=True):
            pat = r"(?<!" + IDCH + r")VIRC\." + re.escape(k) + r"(?!" + IDCH + r")"
            s, n = re.subn(pat, 'VIRC.B.' + k, s)
            n_q += n
        first_import = s.index('import ')
        add = 'import VIRC.%s\n' % f + ('import Brownfield.S2B.InferB\n' if f == 'Sim2' else '')
        s = s[:first_import] + add + s[first_import:]
        hdr = ('/- GENERATED by brownfield/tools/mk_s2b_thin.py from compiler/VIRC/%s.lean (STATUS-vir row 578,\n'
               '   PREDICTIONS-S2B-THIN). Do not edit; regenerate. The THIN B chain: only the declarations whose meaning changes\n'
               '   under TypingB, in namespace VIRC.B; everything else is the original, imported. -/\n' % f)
        tail = ''
        if f in TOPS and TOPS[f] in kept:
            tail = '\n#print axioms VIRC.B.%s\n' % TOPS[f]
        out_s = hdr + s + tail
        dst = 'Brownfield/S2B/%sT.lean' % f
        with open(dst, 'x', encoding='utf-8') as fh:
            fh.write(out_s)
        print('wrote %s (%d lines, %d B; VIRC.<kept> -> VIRC.B.<kept>: %d)' % (dst, out_s.count('\n'), len(out_s.encode()), n_q))
    return 0


if __name__ == '__main__':
    sys.exit(main())
