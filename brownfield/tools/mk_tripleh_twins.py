#!/usr/bin/env python3
"""STATUS-vir row 862 H1 whole (PREDICTIONS-TRIPLEH-H1): TRANSCRIBE the plain rules into their TripleH twins, by script.

Each twin below is the plain declaration's own text, read by NAME from the plain source at the working tree, with every
identifier in the rename map replaced by its twin (whole identifiers only: a Lean identifier is matched with its Unicode,
subscript, prime and `.` characters, so `ldL` never hits `ldLH`, `OpTriple` or `.ldL`). The plain docstring is replaced by a
provenance line. ONE post-rename edit is allowed, and it is named: `jump_congrH` passes `det_app` to `step_backH` (the one
backward rule takes a determinism premise its plain twin lacks). The three rules whose plain proof UNFOLDS `Triple` or has no
forward run to reuse (`ret_rule'H`, `step_backH`, `letIteT_ruleH`) are hand-written in TripleH.lean, outside these regions.

The macros `vstepV`, `vstepVJ` and `vrunVJ` are transcribed the same way, with each rule named FULLY QUALIFIED
(`Brownfield.TH.<twin>`) and each keyword renamed (`vstepV` → `vstepVH`, inside the string literals too).

The output replaces three marker regions of Brownfield/TripleH.lean (each pair must occur exactly once):
  -- BEGIN mk_tripleh_twins rules   / -- END mk_tripleh_twins rules
  -- BEGIN mk_tripleh_twins macros  / -- END mk_tripleh_twins macros
  -- BEGIN mk_tripleh_twins axioms  / -- END mk_tripleh_twins axioms
The axioms region is one `#print axioms Brownfield.TH.<name>` per `theorem` line of the module (derived, never typed).
The rename map is also written to tools/tripleh_rename.tsv (H2's alignment reads it).

usage: python3 -I tools/mk_tripleh_twins.py            (rewrites the three regions in place; prints a per-twin census)
       python3 -I tools/mk_tripleh_twins.py --dry      (prints the regions; writes nothing)
       python3 -I tools/mk_tripleh_twins.py --check    (rc 0 iff the file's regions equal a fresh generation; rc 1 otherwise)
       python3 -I tools/mk_tripleh_twins.py --selftest (the renamer's boundary arms and the refusals; rc 0 iff all pass)
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TARGET = os.path.join(HERE, 'Brownfield', 'TripleH.lean')
MAPFILE = os.path.join(HERE, 'tools', 'tripleh_rename.tsv')

# plain name → twin name. `Triple` is the predicate; the rest are rules. Order is irrelevant (whole-identifier replacement).
RENAME = {
    'Triple': 'TripleH',
    'pure_step_rule': 'pure_step_ruleH', 'letOp_rule': 'letOp_ruleH', 'letE_rule': 'letE_ruleH',
    'pre_conseq': 'pre_conseqH', 'pre_pure': 'pre_pureH', "ret_rule'": "ret_rule'H",
    'letRet_rule': 'letRet_ruleH', 'ite_true_rule': 'ite_true_ruleH', 'ite_false_rule': 'ite_false_ruleH',
    'mopR': 'mopRH', 'ld1': 'ld1H', 'ldL': 'ldLH', 'ldR': 'ldRH', 'stR': 'stRH', 'freeR': 'freeRH',
    'ite_both': 'ite_bothH', 'ite_cases': 'ite_casesH',
    'letIte_true_rule': 'letIte_true_ruleH', 'letIte_false_rule': 'letIte_false_ruleH',
    'letIteT_rule': 'letIteT_ruleH', 'Brownfield.SJ.letIteT_rule': 'letIteT_ruleH',
    'step_back': 'step_backH', 'jump_congr': 'jump_congrH',
    'dispatch': 'dispatchH', 'dispatch_default': 'dispatch_defaultH',
    'enter': 'enterH', 'enter_default': 'enter_defaultH',
}
KEYWORDS = {'vstepV': 'vstepVH', 'vstepVJ': 'vstepVJH', 'vrunVJ': 'vrunVJH'}

# The transcribed rules, in dependency order (each uses only twins above it or in the hand-written probe section).
RULES = [
    ('letRet_rule', 'Brownfield/Green.lean'), ('ite_true_rule', 'Brownfield/Green.lean'),
    ('ite_false_rule', 'Brownfield/Green.lean'), ('ldL', 'Brownfield/Green.lean'), ('stR', 'Brownfield/Green.lean'),
    ('freeR', 'Brownfield/Green.lean'), ('mopR', 'Brownfield/TLGreen.lean'), ('ite_both', 'Brownfield/Stepper.lean'),
    ('ite_cases', 'Brownfield/StepperV.lean'), ('letIte_true_rule', 'Brownfield/S2B/StepW4.lean'),
    ('letIte_false_rule', 'Brownfield/S2B/StepW4.lean'), ('dispatch', 'Brownfield/Stepper.lean'),
    ('dispatch_default', 'Brownfield/Stepper.lean'), ('enter', 'Brownfield/Stepper.lean'),
    ('enter_default', 'Brownfield/Stepper.lean'), ('jump_congr', 'Brownfield/Stepper.lean'),
]
# The one named post-rename edit (rule, old, new): each `old` must occur exactly once in that twin.
EDITS = [('jump_congr', "step_backH (.appFix rfl ha') h", "step_backH (.appFix rfl ha') (det_app (.appFix rfl ha')) h")]
# The transcribed macros: (keyword, source, the block's first-line prefix).
MACROS = [('vstepV', 'Brownfield/StepperV.lean', 'macro "vstepV"'), ('vstepVJ', 'Brownfield/S2B/StepJ.lean', 'macro "vstepVJ"'),
          ('vrunVJ', 'Brownfield/S2B/StepJ.lean', 'syntax "vrunVJ "')]

_IDC = "A-Za-z0-9_'!?Ͱ-Ͽᵢ-ᵪ₀-ₜ℀-⅏"
_IDS = "A-Za-z_Ͱ-Ͽ℀-⅏"
TOKEN = re.compile(r'(?<![' + _IDC + r'.])([' + _IDS + r'][' + _IDC + r'.]*)')
STOP = re.compile(r'^(theorem |def |/--|/-|macro |syntax |macro_rules|end |#|namespace |open |@\[)')


class Refused(Exception):
    pass


def rename(text, mapping):
    """Replace whole identifiers; returns (new text, {old: count})."""
    counts = {}

    def sub(m):
        t = m.group(1)
        if t in mapping:
            counts[t] = counts.get(t, 0) + 1
            return mapping[t]
        return t
    return TOKEN.sub(sub, text), counts


def tokens(text):
    return [m.group(1) for m in TOKEN.finditer(text)]


def block(path, first_prefix=None, theorem=None):
    """The declaration starting at the unique matching line, up to (not including) the next blank line or top-level command."""
    lines = open(os.path.join(HERE, path), encoding='utf-8').read().split('\n')
    if theorem is not None:
        pat = re.compile(r'^theorem ' + re.escape(theorem) + r'(\s|$)')
        hits = [i for i, l in enumerate(lines) if pat.match(l)]
    else:
        hits = [i for i, l in enumerate(lines) if l.startswith(first_prefix)]
    if len(hits) != 1:
        raise Refused(f'{path}: {theorem or first_prefix!r} starts {len(hits)} lines, not 1')
    i = hits[0]
    j = i + 1
    if theorem is None:
        # a syntax block runs through its macro_rules and the rule line
        while j < len(lines) and lines[j].strip() != '':
            j += 1
    else:
        while j < len(lines) and lines[j].strip() != '' and not STOP.match(lines[j]):
            j += 1
    return i + 1, '\n'.join(lines[i:j])


def gen_rules():
    out, census = [], []
    plain_rules = set(RENAME) - {'Triple'}
    for name, path in RULES:
        lineno, text = block(path, theorem=name)
        new, counts = rename(text, RENAME)
        for rule, old, nw in EDITS:
            if rule == name:
                if new.count(old) != 1:
                    raise Refused(f'{name}: the edit needle occurs {new.count(old)} times, not 1')
                new = new.replace(old, nw)
        toks = tokens(new)
        if 'Triple' in toks:
            raise Refused(f'{name}: a `Triple` token survived the rename')
        left = sorted(set(toks) & plain_rules)
        if left:
            raise Refused(f'{name}: plain rule tokens survived: {left}')
        if 'TripleH' not in toks:
            raise Refused(f'{name}: no `TripleH` after the rename')
        out.append(f'/-- Twin of `Brownfield.{name}` ({path}:{lineno}), by rename (tools/mk_tripleh_twins.py). -/\n{new}')
        census.append((name, path, lineno, counts))
    return '\n\n'.join(out), census


def gen_macros():
    qual = {k: 'Brownfield.TH.' + v for k, v in RENAME.items() if k != 'Triple'}
    qual.update(KEYWORDS)
    out, census = [], []
    for kw, path, prefix in MACROS:
        lineno, text = block(path, first_prefix=prefix)
        new, counts = rename(text, qual)
        toks = tokens(new)
        left = sorted(set(toks) & (set(RENAME) | set(KEYWORDS)))
        if left:
            raise Refused(f'{kw}: plain tokens survived: {left}')
        for t in toks:
            if t.startswith('Brownfield.') and not t.startswith('Brownfield.TH.'):
                raise Refused(f'{kw}: a rule outside the twin namespace: {t}')
        out.append(f'/-- Twin of `{kw}` ({path}:{lineno}), by rename: each rule its fully qualified twin. -/\n{new}')
        census.append((kw, path, lineno, counts))
    return '\n\n'.join(out), census


def region(text, tag):
    b, e = f'-- BEGIN mk_tripleh_twins {tag}\n', f'-- END mk_tripleh_twins {tag}'
    if text.count(b) != 1 or text.count(e) != 1:
        raise Refused(f'marker {tag}: BEGIN {text.count(b)}, END {text.count(e)}, not 1 and 1')
    i = text.index(b) + len(b)
    j = text.index(e)
    if j < i:
        raise Refused(f'marker {tag}: END before BEGIN')
    return i, j


def splice(text, tag, body):
    i, j = region(text, tag)
    return text[:i] + body + '\n' + text[j:]


def axioms_block(text):
    names = re.findall(r'^theorem (\S+)', text, flags=re.M)
    return '\n'.join(f'#print axioms Brownfield.TH.{n}' for n in names)


def generate(text):
    rules, rc = gen_rules()
    macros, mc = gen_macros()
    t = splice(text, 'rules', rules)
    t = splice(t, 'macros', macros)
    t = splice(t, 'axioms', axioms_block(t))
    return t, rc, mc


def selftest():
    arms = []
    s = "Triple TripleH OpTriple ldL ldLH .ldL Γldl xldL (ldL) ⟨ldL, h⟩ Brownfield.SJ.letIteT_rule ret_rule' ret_rule'H h.1"
    got, _ = rename(s, RENAME)
    want = ("TripleH TripleH OpTriple ldLH ldLH .ldL Γldl xldL (ldLH) ⟨ldLH, h⟩ letIteT_ruleH ret_rule'H ret_rule'H h.1")
    arms.append(('A1 whole identifiers only', got == want, got))
    got2, _ = rename('macro "vstepV" : tactic => fail "vstepV: no"', KEYWORDS)
    arms.append(('A2 keywords inside strings', got2 == 'macro "vstepVH" : tactic => fail "vstepVH: no"', got2))
    arms.append(('A3 dispatch vs dispatch_default', rename('dispatch dispatch_default', RENAME)[0]
                 == 'dispatchH dispatch_defaultH', ''))
    try:
        region('-- BEGIN mk_tripleh_twins rules\nx\n', 'rules')
        arms.append(('A4 a missing END is refused', False, ''))
    except Refused:
        arms.append(('A4 a missing END is refused', True, ''))
    try:
        block('Brownfield/Stepper.lean', theorem='no_such_rule_xyz')
        arms.append(('A5 an absent rule is refused', False, ''))
    except Refused:
        arms.append(('A5 an absent rule is refused', True, ''))
    ok = all(a[1] for a in arms)
    for a in arms:
        print(('PASS ' if a[1] else 'FAIL ') + a[0] + ('' if a[1] else f'  got: {a[2]}'))
    print(f'mk_tripleh_twins selftest: {sum(a[1] for a in arms)} of {len(arms)} arms pass')
    return 0 if ok else 1


def main(argv):
    if '--selftest' in argv:
        return selftest()
    text = open(TARGET, encoding='utf-8').read()
    try:
        new, rc, mc = generate(text)
    except Refused as e:
        print(f'mk_tripleh_twins: REFUSED: {e}')
        return 2
    for name, path, lineno, counts in rc + mc:
        print(f'twin {name} <- {path}:{lineno}  renames ' + ' '.join(f'{k}x{v}' for k, v in sorted(counts.items())))
    print(f'rules {len(rc)}, macros {len(mc)}, axiom lines {axioms_block(new).count(chr(10)) + 1}')
    if '--check' in argv:
        same = new == text
        print('mk_tripleh_twins --check: ' + ('EQUAL (the regions are a fresh generation)' if same else 'DIFFERS'))
        return 0 if same else 1
    if '--dry' in argv:
        for tag in ('rules', 'macros', 'axioms'):
            i, j = region(new, tag)
            print(f'===== {tag} =====\n' + new[i:j])
        return 0
    with open(TARGET, 'w', encoding='utf-8') as f:
        f.write(new)
    with open(MAPFILE, 'w', encoding='utf-8') as f:
        f.write('plain\ttwin\n' + ''.join(f'{k}\t{v}\n' for k, v in RENAME.items()))
    print(f'wrote {os.path.relpath(TARGET, HERE)} and {os.path.relpath(MAPFILE, HERE)}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
