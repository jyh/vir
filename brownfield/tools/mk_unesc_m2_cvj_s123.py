"""STATUS-vir row 745, m2's stages 1+2 and 3 (PREDICTIONS-HARDENED-MJ-1): derive S2B/TypedMj, StaticsMj, EnvMj, TransferMj,
TransferMjV, SrcMj and SrcTypedMj from TypedMv … SrcTypedMv by TOKEN-LEVEL renames (tools/mk_unesc_m2_cvj.py's rules, plus `Γm` →
`Γmj` and `SRCM` → `SRCMJ` wherever they occur in a token, dotted tokens included; every token a rule touches is printed; none
renamed twice; the stale check is by pattern), one provenance line per file, and the hand edits below (each anchor at its stated
count): `hbyte` on mj_value_typed (TransferMjV), passed to unesc_m2_cvj_value; in SrcMj `import Brownfield.S2B.StepJ`, `vrunRSNJ`
for `vrunRSN` (12) and, with --budget N --reading R, one DISCLOSED `set_option maxHeartbeats N in` before y8R's docstring (block 8
holds a poison statement in each arm of its `o + 1 = 0` test: D6's y12R measured 214,199, p1's y9R 203,091). Its own check: the
derived text, every renamed token mapped back, differs from the source only in the lines added or edited (printed).
usage: python3 -I tools/mk_unesc_m2_cvj_s123.py [--budget N --reading R] BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

args = sys.argv[1:]
budget = reading = None
if args[:1] == ['--budget']:
    budget, reading, args = args[1], args[3], args[4:]
src_dir, out_dir = args
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
WHOLE = [('GreenUnescM2Cv', 'GreenUnescM2CvJ'), ('UnescM2CvProbe', 'UnescM2CvjProbe'), ('mcv', 'mcvj'), ('unesc_m2_cv_', 'unesc_m2_cvj_')]
RULES = [(re.compile(r'(?<![a-z])mv(?![a-z])'), 'mj'), (re.compile(r'Mv(?![a-z])'), 'Mj'), (re.compile(r'MV(?![A-Za-z0-9])'), 'MJ'),
         (re.compile(r'Γm(?![A-Za-z0-9_])'), 'Γmj'), (re.compile(r'SRCM(?![A-Z])'), 'SRCMJ'),
         # the pre-pin open census (REDECLARED x7): m2's typed names carry no `Mv`; rename them by their own forms
         (re.compile(r'eTyM(?![A-Za-z0-9_])'), 'eTyMj'), (re.compile(r'lift_tyM(?![A-Za-z0-9_])'), 'lift_tyMj'),
         (re.compile(r'(ctl|own)M_'), r'\1Mj_')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)'


def ren_tok(x):
    if x.endswith('.py') or x.endswith('.lean'):
        return x
    for old, new in WHOLE:
        x = x.replace(old, new)
    for rx, new in RULES:
        x = rx.sub(new, x)
    return x


def stale(x):
    if x.endswith('.py') or x.endswith('.lean'):
        return False
    return bool(('GreenUnescM2Cv' in x and 'GreenUnescM2CvJ' not in x) or 'UnescM2CvProbe' in x or ('mcv' in x and 'mcvj' not in x)
                or 'unesc_m2_cv_' in x or re.search(r'(?<![a-z])mv(?![a-z])', x) or re.search(r'Mv(?![a-z])', x)
                or re.search(r'MV(?![A-Za-z0-9])', x) or re.search(r'Γm(?![A-Za-z0-9_])', x) or re.search(r'SRCM(?![A-Z])', x)
                or re.search(r'eTyM(?![A-Za-z0-9_])', x) or re.search(r'lift_tyM(?![A-Za-z0-9_])', x) or re.search(r'(ctl|own)M_', x))


EDITS = {
    'TypedMv': [], 'StaticsMv': [], 'EnvMv': [], 'TransferMv': [], 'SrcTypedMv': [],
    'TransferMvV': [('    (hU : ((allU fr ff L).length : Int) + 1 ≤ Lu)\n', '    (hU : ((allU fr ff L).length : Int) + 1 ≤ Lu) ' + HB + '\n', 1),
                    ('hLz hLn hU σ σf hP hd hwf', 'hLz hLn hU hbyte σ σf hP hd hwf', 1)],
    'SrcMv': [('vrunRSN FatMj_subst', 'vrunRSNJ FatMj_subst', 12),
              ('import Brownfield.GreenUnescM2CvJ\n', 'import Brownfield.GreenUnescM2CvJ\nimport Brownfield.S2B.StepJ\n', 1)],
}
if budget:
    EDITS['SrcMv'].append(('/-- Block 8 (if.end):', '-- row 745 (MJ-1): a disclosed budget, measured need %s\n'
                           'set_option maxHeartbeats %s in\n/-- Block 8 (if.end):' % (reading, budget), 1))
NOTE = {'TransferMvV': '; then by hand: `hbyte` in the value theorem, passed to unesc_m2_cvj_value',
        'SrcMv': '; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 8 poison statements are stepped with no hand step'
                 + ('; one disclosed budget on y8R' if budget else '')}


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


for stem in ['TypedMv', 'StaticsMv', 'EnvMv', 'TransferMv', 'TransferMvV', 'SrcMv', 'SrcTypedMv']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%s.lean' % stem)).read()
    out_name = ren_tok(stem)
    print('%s.lean' % out_name)
    touched = {}

    def sub(m):
        y = ren_tok(m.group(0))
        if y != m.group(0):
            touched[m.group(0)] = y
        return y
    t = TOK.sub(sub, src)
    print('  %d tokens renamed: %s' % (len(touched), sorted(touched)))
    again = sorted({x for x in TOK.findall(t) if ren_tok(x) != x and x not in touched.values()})
    assert not again, (stem, 'would rename again', again)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    prov = ('  [row 745 m2 stages 1-3, PREDICTIONS-HARDENED-MJ-1: DERIVED from %s.lean by token renames for the HARDENED '
            '(`--poison-join --movechk-formed`) loop%s]\n' % (stem, NOTE.get(stem, '')))
    assert t.startswith('/-\n')
    t = '/-\n' + prov + t[3:]
    inv = {}
    for a, b in touched.items():
        assert inv.setdefault(b, a) == a, ('rename not injective', b)
    back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
    d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
         if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
    print('  self-check: %d changed line(s) after mapping names back' % len(d))
    for l in d[:6]:
        print('   ', l[:140])
    open(os.path.join(out_dir, '%s.lean' % out_name), 'x').write(t)
