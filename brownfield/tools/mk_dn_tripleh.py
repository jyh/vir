#!/usr/bin/env python3
"""STATUS-vir row 862 H2 (PREDICTIONS-TRIPLEH-H2): REGENERATE DnClaim's proof (GreenDnJ, J2, J3, J4) against `TripleH`, by script.

Never retyped. For each plain file Brownfield/GreenDnJ{,2,3,4}.lean this writes a twin Brownfield/GreenDnJH{,2,3,4}.lean holding
the plain file's declarations that REACH `Triple`, each the plain text with whole identifiers renamed:
  * every rule and the predicate from tools/tripleh_rename.tsv (H1's map: `Triple` → `TripleH`, `mopR` → `mopRH`, …);
  * the stepper's keywords (`vrunVJ` → `vrunVJH`, `vstepVJ` → `vstepVJH`, `vstepV` → `vstepVH`: mk_tripleh_twins.KEYWORDS);
  * H2's OWN rows, DERIVED: a declaration of GreenDnJ* whose STATEMENT holds the token `Triple` (a theorem: its text before the
    first `:=`; a def or abbrev: its whole text) is renamed to `<name>H`. Written to tools/tripleh_rename_h2.tsv.
SELECTION, derived, never listed: a declaration is regenerated when its code (comments stripped) holds a token of the rename
map's domain or the name of a declaration already selected, to a fixpoint over the four files in order. Every other
declaration (the arithmetic lemmas, the closed stores' `decide +kernel` runs, the defs) is reused by IMPORT, not re-elaborated.
NAMESPACE: the twins are declared in `Brownfield.DNV.Tot`, NESTED in the plain `Brownfield.DNV`, so every name the plain text
does not rename resolves exactly as it did there (innermost namespace first; a twin shadows its plain declaration with the
same name, which is the intent), and no `open Brownfield.DNV` is needed. The rule twins come from
`open Brownfield.TH (<the TH names the regenerated text uses>)`, the list derived so that tools/open_census.py checks each.
Each twin's docstring is a provenance line; `section`/`variable`/`end` lines are kept in place; `set_option … in` lines stay
before the declaration they prefix; `#print axioms` lines are derived, one per regenerated `theorem`.
After the rename each regenerated declaration is REFUSED if a `Triple` token, a plain rule token or a plain keyword survives
in its code. No hand edit is made by this tool.

usage: python3 -I tools/mk_dn_tripleh.py             (writes the four twins and tools/tripleh_rename_h2.tsv; prints a census)
       python3 -I tools/mk_dn_tripleh.py --dry DIR   (writes the four twins into DIR instead; nothing in the tree)
       python3 -I tools/mk_dn_tripleh.py --check     (rc 0 iff the four twins and the map equal a fresh generation)
       python3 -I tools/mk_dn_tripleh.py --selftest  (the chunker, the selection fixpoint, the OWN rule and the refusals)
LIMITS: top-level commands are recognised at column 0 only; a docstring or comment is closed by the first `-/` after its
start (no nesting); a theorem's statement is cut at its first `:=` (a binder default would cut it short, none occur in the
four files at the pin); names are compared as whole tokens, so a qualified use `DNV.x` of a selected `x` is NOT renamed or
selected (the census prints any such token it finds).
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
import mk_tripleh_twins as twins  # noqa: E402  (TOKEN, rename(), tokens(), KEYWORDS: one tokeniser for H1 and H2)

PLAIN = ['GreenDnJ', 'GreenDnJ2', 'GreenDnJ3', 'GreenDnJ4']
NS_PLAIN, NS_TWIN, NS_TH = 'Brownfield.DNV', 'Brownfield.DNV.Tot', 'Brownfield.TH'
MAPFILE = os.path.join(HERE, 'tools', 'tripleh_rename.tsv')
OWNFILE = os.path.join(HERE, 'tools', 'tripleh_rename_h2.tsv')
TOOL = 'tools/mk_dn_tripleh.py'

CMD = re.compile(r'^(theorem|lemma|def|abbrev|example|instance|section|variable|end|namespace|open|import|#print|set_option'
                 r'|/-|@\[|private|noncomputable|macro|syntax)(\s|$|!|-)')
DECL = re.compile(r'^(theorem|lemma|def|abbrev|instance)\s+(\S+)')
TH_DECL = re.compile(r'^(?:theorem|def|abbrev|macro|syntax)\s+(\S+)', re.M)


class Refused(Exception):
    pass


def code(s):
    """Comments and string literals removed (prose is not a use): tools/tripleh_population.py's strip."""
    s = re.sub(r'/-.*?-/', ' ', s, flags=re.S)
    s = re.sub(r'--[^\n]*', ' ', s)
    return re.sub(r'"[^"\n]*"', ' ', s)


def toks(s):
    return set(twins.tokens(code(s)))


def chunks(text):
    """Top-level commands, in order: [(kind, first line number, text)]. A comment chunk runs to its closing `-/`."""
    lines = text.split('\n')
    out, i = [], 0
    while i < len(lines):
        l = lines[i]
        if l.strip() == '':
            i += 1
            continue
        if not CMD.match(l):
            raise Refused(f'line {i + 1}: text at column 0 that is not a command: {l[:60]!r}')
        j = i
        if l.startswith('/-'):
            while '-/' not in lines[j][(2 if j == i else 0):]:
                j += 1
                if j >= len(lines):
                    raise Refused(f'line {i + 1}: an unclosed comment')
            j += 1
        else:
            j = i + 1
            while j < len(lines) and not CMD.match(lines[j]) and not (lines[j].strip() == '' and _blank_ends(lines, j)):
                if lines[j][:1].strip() and not lines[j].startswith('|'):
                    raise Refused(f'line {j + 1}: text at column 0 inside a command that is not a command: {lines[j][:60]!r}')
                j += 1
        body = '\n'.join(lines[i:j]).rstrip('\n')
        kind = 'doc' if l.startswith('/--') else 'comment' if l.startswith('/-') else l.split()[0]
        out.append((kind, i + 1, body))
        i = j
    return out


def _blank_ends(lines, j):
    """A blank line ends a command only when the next non-blank line is a command (a proof may hold blank lines)."""
    k = j
    while k < len(lines) and lines[k].strip() == '':
        k += 1
    return k >= len(lines) or bool(CMD.match(lines[k]))


def units(text):
    """Group chunks: a declaration unit is [set_option … in]* [docstring]? declaration. Others pass through as single chunks."""
    cs, out, pend = chunks(text), [], []
    for kind, ln, body in cs:
        if kind == 'set_option' and body.rstrip().endswith(' in'):
            pend.append((kind, ln, body))
            continue
        if kind == 'doc':
            pend.append((kind, ln, body))
            continue
        m = DECL.match(body)
        if m or kind == 'example':
            sets = [b for k, _, b in pend if k == 'set_option']
            out.append({'kind': 'decl', 'what': kind, 'name': m.group(2) if m else None, 'line': ln, 'sets': sets,
                        'body': body})
            pend = []
            continue
        if pend:
            raise Refused(f'line {ln}: a docstring or `set_option … in` is not followed by a declaration')
        out.append({'kind': kind, 'line': ln, 'body': body})
    if pend:
        raise Refused('a trailing docstring or `set_option … in` with no declaration')
    return out


def statement(u):
    """A theorem's statement (its text before the first `:=`); a def's or abbrev's whole text."""
    if u['what'] in ('def', 'abbrev'):
        return u['body']
    return u['body'].split(':=', 1)[0]


def load_map():
    rows = [l.split('\t') for l in open(MAPFILE, encoding='utf-8').read().split('\n')[1:] if l]
    return {a: b for a, b in rows}


def plan(files):
    """files: [(stem, text)]. Returns (own, selected names, per-file units)."""
    base = load_map()
    base.update(twins.KEYWORDS)
    per = [(stem, units(text)) for stem, text in files]
    own = {}
    for _, us in per:
        for u in us:
            if u['kind'] == 'decl' and u['name'] and 'Triple' in toks(statement(u)):
                own[u['name']] = u['name'] + 'H'
    mapping = dict(base)
    mapping.update(own)
    sel = set()
    for _, us in per:
        for u in us:
            if u['kind'] != 'decl' or not u['name']:
                continue
            if toks(u['body']) & (set(mapping) | sel):
                sel.add(u['name'])
    return own, mapping, sel, per


def regen(stem, us, mapping, sel, prev):
    out_decls, census, thnames = [], [], set()
    th_all = th_names()
    plain_rules = set(load_map()) | set(twins.KEYWORDS)
    for u in us:
        if u['kind'] == 'decl':
            if not u['name'] or u['name'] not in sel:
                continue
            new, counts = twins.rename(u['body'], mapping)
            ct = toks(new)
            if 'Triple' in ct:
                raise Refused(f'{stem}.{u["name"]}: a `Triple` token survived the rename')
            left = sorted(ct & plain_rules - {'Triple'})
            if left:
                raise Refused(f'{stem}.{u["name"]}: plain rule or keyword tokens survived: {left}')
            thnames |= ct & th_all
            nm = mapping.get(u['name'], u['name'])
            doc = (f'/-- Twin of `{NS_PLAIN}.{u["name"]}` (Brownfield/{stem}.lean:{u["line"]}), by rename '
                   f'({TOOL}). -/')
            out_decls.append('\n'.join(u['sets'] + [doc, new]))
            census.append((u['what'], u['name'], nm, counts))
        elif u['kind'] in ('section', 'variable'):
            out_decls.append(twins.rename(u['body'], mapping)[0])
        elif u['kind'] == 'end' and u['body'].strip() == 'end':
            out_decls.append('end')
        elif u['kind'] in ('import', 'namespace', 'open', 'end', '#print', 'comment', 'doc'):
            continue
        else:
            raise Refused(f'{stem}:{u["line"]}: an unhandled top-level command {u["kind"]!r}')
    # drop empty sections (a `section`/`variable` run closed by `end` with no declaration between)
    body, k = [], 0
    while k < len(out_decls):
        if out_decls[k].startswith('section'):
            j = k + 1
            while j < len(out_decls) and out_decls[j].startswith('variable'):
                j += 1
            if j < len(out_decls) and out_decls[j] == 'end':
                k = j + 1
                continue
        body.append(out_decls[k])
        k += 1
    n = '' if stem == 'GreenDnJ' else stem[len('GreenDnJ'):]
    imports = [f'import Brownfield.{stem}', 'import Brownfield.TripleH' if prev is None else f'import Brownfield.{prev}']
    opens = sorted(thnames)
    header = (f'/-\n  STATUS-vir row 862 H2 (PREDICTIONS-TRIPLEH-H2; GENERATED by {TOOL} from Brownfield/{stem}.lean, do not edit):\n'
              f'  the TOTAL twin of that file\'s declarations that reach `Triple`, each the plain text with whole identifiers renamed\n'
              f'  (tools/tripleh_rename.tsv, the stepper\'s keywords, tools/tripleh_rename_h2.tsv). Declared in `{NS_TWIN}`, nested in\n'
              f'  the plain namespace, so every name the text does not rename resolves as it did there; the rest of the plain file\n'
              f'  is reused by import.\n-/')
    thm = [mapping.get(c[1], c[1]) for c in census if c[0] == 'theorem']
    text = (header + '\n' + '\n'.join(imports) + '\n\n' + f'namespace {NS_TWIN}\nopen VIRC VIRL1 VIRL2\n'
            + (f'open {NS_TH} ({" ".join(opens)})\n' if opens else '') + '\n' + '\n\n'.join(body) + '\n\n'
            + f'end {NS_TWIN}\n\n' + ''.join(f'#print axioms {NS_TWIN}.{t}\n' for t in thm))
    return f'GreenDnJH{n}', text, census, opens


def th_names():
    t = open(os.path.join(HERE, 'Brownfield', 'TripleH.lean'), encoding='utf-8').read()
    return set(TH_DECL.findall(t))


def generate():
    files = [(s, open(os.path.join(HERE, 'Brownfield', s + '.lean'), encoding='utf-8').read()) for s in PLAIN]
    own, mapping, sel, per = plan(files)
    outs, prev = [], None
    for stem, us in per:
        name, text, census, opens = regen(stem, us, mapping, sel, prev)
        outs.append((name, text, census, opens, stem))
        prev = name
    ownmap = 'plain\ttwin\n' + ''.join(f'{k}\t{v}\n' for k, v in own.items())
    return own, sel, outs, ownmap


def selftest():
    arms = []
    src = ('/- header -/\nimport X\n\nnamespace Brownfield.DNV\nopen VIRC\n\n'
           'def TA : Prop :=\n  Triple P e Q\n\n'
           'theorem uses_ta (h : TA) : TA := by\n  exact h\n\n'
           'theorem free_one : 1 = 1 := rfl\n\n'
           'set_option maxHeartbeats 0 in\n/-- doc -/\ntheorem late : free_one = free_one := by\n\n  rfl\n\n'
           'theorem proof_only : True := by\n  have := mopR\n  trivial\n\nend Brownfield.DNV\n')
    us = units(src)
    late = [u for u in us if u.get('name') == 'late'][0]
    arms.append(('A1 set_option and docstring attach; a blank line inside a proof does not end it',
                 late['sets'] == ['set_option maxHeartbeats 0 in'] and late['body'].endswith('rfl'), late))
    old_map = load_map
    try:
        globals()['load_map'] = lambda: {'Triple': 'TripleH', 'mopR': 'mopRH'}
        own, mapping, sel, _ = plan([('GreenDnJ', src)])
        arms.append(('A2 OWN: a def holding Triple in its body; not a theorem holding a rule only in its proof',
                     own == {'TA': 'TAH'}, own))
        arms.append(('A3 selection is a fixpoint: TA, uses_ta (by name), proof_only (by rule); not free_one, late',
                     sel == {'TA', 'uses_ta', 'proof_only'}, sel))
        try:
            # the plant: the map knows `mopR` is a plain rule, the mapping handed to regen omits it, so `mopR` survives
            regen('GreenDnJ', units(src), {'Triple': 'TripleH', 'TA': 'TAH'}, {'proof_only'}, None)
            arms.append(('A4 a plain rule token that survives the rename is refused', False, ''))
        except Refused:
            arms.append(('A4 a plain rule token that survives the rename is refused', True, ''))
    finally:
        globals()['load_map'] = old_map
    try:
        units('theorem a : True := trivial\nfoo bar\n')
        arms.append(('A5 text at column 0 that is not a command is refused', False, ''))
    except Refused:
        arms.append(('A5 text at column 0 that is not a command is refused', True, ''))
    ok = all(a[1] for a in arms)
    for a in arms:
        print(('PASS ' if a[1] else 'FAIL ') + a[0] + ('' if a[1] else f'  got: {a[2]}'))
    print(f'mk_dn_tripleh selftest: {sum(a[1] for a in arms)} of {len(arms)} arms pass')
    return 0 if ok else 1


def main(argv):
    if '--selftest' in argv:
        return selftest()
    try:
        own, sel, outs, ownmap = generate()
    except Refused as e:
        print(f'mk_dn_tripleh: REFUSED: {e}')
        return 2
    print(f'OWN (Triple-stated, renamed <name>H) {len(own)}: {sorted(own)}')
    print(f'selected {len(sel)} declarations over {len(outs)} files')
    for name, text, census, opens, stem in outs:
        nth = sum(1 for c in census if c[0] == 'theorem')
        print(f'{stem} -> {name}: {len(census)} declarations ({nth} theorems), {text.count(chr(10))} lines; '
              f'open {NS_TH} ({" ".join(opens)})')
        for what, nm, tw, counts in census:
            print(f'  {what} {nm}' + (f' -> {tw}' if tw != nm else '') + '  renames '
                  + ' '.join(f'{k}x{v}' for k, v in sorted(counts.items())))
    allq = set()
    for _, text, _, _, _ in outs:
        decls = '\n'.join(l for l in text.split('\n') if not l.startswith('#print'))
        allq |= {t for t in toks(decls) if '.' in t and t.split('.')[-1] in sel}
    print(f'qualified uses of a selected name (NOT renamed): {sorted(allq)}')
    if '--check' in argv:
        same = all(open(os.path.join(HERE, 'Brownfield', n + '.lean'), encoding='utf-8').read() == t
                   if os.path.exists(os.path.join(HERE, 'Brownfield', n + '.lean')) else False for n, t, _, _, _ in outs)
        same = same and os.path.exists(OWNFILE) and open(OWNFILE, encoding='utf-8').read() == ownmap
        print('mk_dn_tripleh --check: ' + ('EQUAL (the twins and the map are a fresh generation)' if same else 'DIFFERS'))
        return 0 if same else 1
    if '--dry' in argv:
        d = argv[argv.index('--dry') + 1]
        for n, t, _, _, _ in outs:
            with open(os.path.join(d, n + '.lean'), 'w', encoding='utf-8') as f:
                f.write(t)
        print(f'wrote {len(outs)} twins into {d}')
        return 0
    for n, t, _, _, _ in outs:
        with open(os.path.join(HERE, 'Brownfield', n + '.lean'), 'w', encoding='utf-8') as f:
            f.write(t)
    with open(OWNFILE, 'w', encoding='utf-8') as f:
        f.write(ownmap)
    print(f'wrote {", ".join("Brownfield/" + n + ".lean" for n, _, _, _, _ in outs)} and tools/tripleh_rename_h2.tsv')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
