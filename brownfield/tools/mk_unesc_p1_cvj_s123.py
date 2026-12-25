"""STATUS-vir row 745, p1's stages 1+2 and 3 (PREDICTIONS-HARDENED-UPJ-1): derive S2B/TypedUpj, StaticsUpj, EnvUpj, TransferUpj,
SrcUpj and SrcTypedUpj from TypedUp … SrcTypedUp by TOKEN-LEVEL renames (tools/mk_unesc_p1_cvj.py's rules, plus the exact tokens
`Γp` → `Γpj`, `SRCP` → `SRCPJ`, `unesc_p1_cv_srcInRange` → `unesc_p1_cvj_srcInRange`; every token a rule touches is printed; none
renamed twice, asserted), one provenance line per file, and the hand edits below (each anchor at its stated count): `hbyte` on
upj_value_typed, passed to the hardened value claim; in SrcUpj `import Brownfield.S2B.StepJ`, `vrunRSNJ` for `vrunRSN` (15) and,
with --budget N, one DISCLOSED `set_option maxHeartbeats N in` on y9R alone (block 9 holds a poison statement in each arm of its
`o + 1 = 0` test, the shape whose D6 twin y12R measured 214,199, UJ-2). Its own check: the derived text, every renamed token mapped
back, differs from the source only in the lines added or edited (printed).
usage: python3 -I tools/mk_unesc_p1_cvj_s123.py [--budget N --reading R] BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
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
WHOLE = [('GreenUnescD6P1CvV', 'GreenUnescD6P1CvJV'), ('UnescD6P1CvProbe', 'UnescD6P1CvjProbe'), ('mcv', 'mcvj'),
         ('unesc_packed_p1_cv_value', 'unesc_packed_p1_cvj_value'), ('unesc_p1_cv_srcInRange', 'unesc_p1_cvj_srcInRange')]
EXACT = {'Γp': 'Γpj', 'SRCP': 'SRCPJ', 'Brownfield.SRCP': 'Brownfield.SRCPJ'}
RULES = [(re.compile(r'(?<![a-z])up(?![a-z])'), 'upj'), (re.compile(r'Up(?![a-z])'), 'Upj'), (re.compile(r'(?<![A-Z])UP(?![A-Z])'), 'UPJ')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)'


def ren_tok(x):
    if x in EXACT:
        return EXACT[x]
    # UPJ-1 ADDENDUM 1 (bf-593): a dotted token (`Γp.length`) is one token here, so the exact rule missed it; prefix rule
    if x.startswith('Γp.'):
        return 'Γpj.' + x[3:]
    if x.startswith('SRCP.'):
        x = 'SRCPJ.' + x[5:]
    elif x.startswith('Brownfield.SRCP.'):
        x = 'Brownfield.SRCPJ.' + x[16:]
    for old, new in WHOLE:
        x = x.replace(old, new)
    if x == 'up':
        return x
    for rx, new in RULES:
        x = rx.sub(new, x)
    return x


EDITS = {
    'Typed': [], 'Statics': [], 'Env': [], 'SrcTyped': [],
    'Transfer': [('    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat)\n',
                  '    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) ' + HB + '\n', 1),
                 ('hseg hnb hSD σ σf hP hd hwf', 'hseg hnb hSD hbyte σ σf hP hd hwf', 1)],
    'Src': [('vrunRSN FatUpj_subst', 'vrunRSNJ FatUpj_subst', 15),
            ('import Brownfield.GreenUnescD6P1CvJV\n', 'import Brownfield.GreenUnescD6P1CvJV\nimport Brownfield.S2B.StepJ\n', 1)],
}
if budget:
    # the `in` line goes BEFORE the docstring (card docstring-after-set-option: `/-- -/` then `set_option … in` is a parse error)
    EDITS['Src'].append(('/-- Block 9 (if.end):', '-- row 745 (UPJ-1): a disclosed budget, measured need %s\n'
                         'set_option maxHeartbeats %s in\n/-- Block 9 (if.end):' % (reading, budget), 1))
NOTE = {'Transfer': '; then by hand: `hbyte` in upj_value_typed',
        'Src': '; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 7 poison statements are stepped with no hand step'
               + ('; one disclosed budget on y9R' if budget else '')}


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


for stem in ['Typed', 'Statics', 'Env', 'Transfer', 'Src', 'SrcTyped']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sUp.lean' % stem)).read()
    print('%sUpj.lean' % stem)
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
    stale = sorted({x for x in TOK.findall(t) if 'GreenUnescD6P1CvV' in x or 'UnescD6P1CvProbe' in x
                    or ('mcv' in x and 'mcvj' not in x) or 'p1_cv_' in x
                    or re.search(r'Γp(?!j)', x) or re.search(r'SRCP(?!J)', x)})
    assert not stale, (stem, stale)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    prov = ('  [row 745 p1 stages 1-3, PREDICTIONS-HARDENED-UPJ-1: DERIVED from %sUp.lean by token renames for the HARDENED '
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
    for l in d[:8]:
        print('   ', l[:140])
    open(os.path.join(out_dir, '%sUpj.lean' % stem), 'x').write(t)
