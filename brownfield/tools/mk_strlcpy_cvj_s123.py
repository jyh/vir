"""STATUS-vir row 746, strlcpy's stages 1+2 and 3 (PREDICTIONS-HARDENED-LJ-1): derive S2B/TypedSvj, StaticsSvj, EnvSvj, TransferSvj,
SrcSvj and SrcTypedSvj from TypedSv … SrcTypedSv by TOKEN-LEVEL renames (tools/mk_strlcpy_cvj.py's family, plus `Γs` → `Γsj`,
`SRCS` → `SRCSJ` wherever they occur in a token, dotted tokens included, and the typed names that carry no family token: `eTyS`,
`lift_tyS`, `ctlS_`, `ownS_`; every token a rule touches is printed; none renamed twice; the stale check is by pattern), one
provenance line per file, and the hand edits below (each anchor at its stated count): `hbyte` on svj_value_typed (TransferSvj),
passed to strlcpy_cvj_value; in SrcSvj `import Brownfield.S2B.StepJS`, `vrunRSJ` for `vrunRS` (22) and `vrunRSBJ` for `vrunRSB`
(1), and with --budget N --reading R DECL, one DISCLOSED `set_option maxHeartbeats N in` before DECL's docstring.
It also writes S2B/StepJS.lean (NEW): `vstepRSJ`/`vrunRSJ` and `vstepRSBJ`/`vrunRSBJ`, SrcRS's `vstepRS`/`vstepRSB` first, then
StepJ's two hardened alternatives exactly as `vstepRSNJ` adds them to `vstepRSN` (`srcR_pj` for a poison statement, `srcR_ret` for
its else arm's `ret`). SrcSv is walked by the deciding steppers (src's movechk guard `o + 1 = 0` decided from context), not by
`vrunRSN`, which splits it; StepJ had no hardened twin of them. Its own check: the derived text, every renamed token mapped back,
differs from the source only in the lines added or edited (printed).
usage: python3 -I tools/mk_strlcpy_cvj_s123.py [--budget N --reading R DECL] BROWNFIELD_DIR OUT_DIR
       (OUT_DIR/<name>.lean opened 'x'; OUT_DIR is the S2B directory or a scratch one)"""
import difflib
import os
import re
import sys

args = sys.argv[1:]
budget = reading = bdecl = None
if args[:1] == ['--budget']:
    budget, reading, bdecl, args = args[1], args[3], args[4], args[5:]
src_dir, out_dir = args
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
WHOLE = [('GreenStrlcpyCv', 'GreenStrlcpyCvJ'), ('StrlcpyCvProbe', 'StrlcpyCvjProbe'), ('mcv', 'mcvj'),
         ('strlcpy_cv_', 'strlcpy_cvj_')]
RULES = [(re.compile(r'(?<![a-z])sv(?![a-z])'), 'svj'), (re.compile(r'Sv(?![a-z])'), 'Svj'),
         (re.compile(r'SV(?![A-Za-z0-9])'), 'SVJ'), (re.compile(r'Γs(?![A-Za-z0-9_])'), 'Γsj'),
         (re.compile(r'SRCS(?![A-Z])'), 'SRCSJ'),
         # the typed names that carry no family token (m2's pre-pin census lesson: they would be REDECLARED in S2BS)
         (re.compile(r'eTyS(?![A-Za-z0-9_])'), 'eTySj'), (re.compile(r'lift_tyS(?![A-Za-z0-9_])'), 'lift_tySj'),
         (re.compile(r'(ctl|own)S_'), r'\1Sj_')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Ls : Int) → 0 ≤ fs (s + j) ∧ fs (s + j) ≤ 255)'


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
    return bool(('GreenStrlcpyCv' in x and 'GreenStrlcpyCvJ' not in x) or 'StrlcpyCvProbe' in x
                or ('mcv' in x and 'mcvj' not in x) or 'strlcpy_cv_' in x
                or re.search(r'(?<![a-z])sv(?![a-z])', x) or re.search(r'Sv(?![a-z])', x)
                or re.search(r'SV(?![A-Za-z0-9])', x) or re.search(r'Γs(?![A-Za-z0-9_])', x) or re.search(r'SRCS(?![A-Z])', x)
                or re.search(r'eTyS(?![A-Za-z0-9_])', x) or re.search(r'lift_tyS(?![A-Za-z0-9_])', x)
                or re.search(r'(ctl|own)S_', x))


EDITS = {
    'TypedSv': [], 'StaticsSv': [], 'EnvSv': [], 'SrcTypedSv': [],
    'TransferSv': [('(hLn : NoZ s fs L)\n    (σ σf : Store)', '(hLn : NoZ s fs L) ' + HB + '\n    (σ σf : Store)', 1),
                   ('hLz hLn σ σf hP hd hwf', 'hLz hLn hbyte σ σf hP hd hwf', 1)],
    'SrcSv': [('vrunRS FatSvj_subst', 'vrunRSJ FatSvj_subst', 22), ('vrunRSB FatSvj_subst', 'vrunRSBJ FatSvj_subst', 1),
              ('import Brownfield.GreenStrlcpyCvJ2\n', 'import Brownfield.GreenStrlcpyCvJ2\nimport Brownfield.S2B.StepJS\n', 1)],
}
BUDGET_TEXT = None
if budget:
    # placed BEFORE the declaration's docstring (a `set_option … in` after a docstring is a parse error: card
    # docstring-after-set-option); the anchor is the docstring's first line, found from the plain file below
    BUDGET_TEXT = '-- row 746 (LJ-1): a disclosed budget, measured need %s\nset_option maxHeartbeats %s in\n' % (reading, budget)


def budget_anchor(text, decl):
    i = text.index('\ntheorem %s ' % decl)
    assert text.count('\ntheorem %s ' % decl) == 1
    pre = text[:i + 1]
    if pre.endswith('-/\n'):
        j = pre.rindex('\n/--') + 1
    else:
        j = i + 1
    k = text.index('\n', j)
    return text[j:k + 1]
NOTE = {'TransferSv': '; then by hand: `hbyte` in the value theorem, passed to strlcpy_cvj_value',
        'SrcSv': '; then by hand: `vrunRSJ`/`vrunRSBJ` (StepJS) for `vrunRS`/`vrunRSB`, so the poison statements are stepped with no'
                 ' hand step' + ('; one disclosed budget on %s' % bdecl if budget else '')}


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


STEPJS = '''/-
  STATUS-vir row 746 (PREDICTIONS-HARDENED-LJ-1): the hardened twins of SrcRS's DECIDING in-range steppers. `vstepRSJ` is `vstepRS`,
  then StepJ's two alternatives exactly as `vstepRSNJ` adds them to `vstepRSN`: `srcR_pj` for a `--poison-join` statement (its
  condition in range by `hinr`; its else arm and the rest left as goals) and `srcR_ret` for the else arm's closing `ret`.
  `vstepRSBJ` is the same over `vstepRSB`. `vstepRS`/`vstepRSB` decide a `.prim` guard from context (T's movechk test
  `o + 1 = 0`) where `vstepRSN` splits it, so a block holding one read in each arm of that guard walks ONE of them.
  Generated by tools/mk_strlcpy_cvj_s123.py. Macros only: no declaration.
-/
import Brownfield.S2B.StepJ
import Brownfield.S2B.SrcRS

namespace Brownfield
open VIRC VIRL1 VIRL2

macro "vstepRSJ" : tactic => `(tactic| first
  | vstepRS
  | refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) ?_ ?_
  | exact Brownfield.SR.srcR_ret (Brownfield.SR.inR_of_noPrim rfl))

syntax "vrunRSJ " ident : tactic
macro_rules
  | `(tactic| vrunRSJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSJ; try vnorm $h))))

macro "vstepRSBJ" : tactic => `(tactic| first
  | vstepRSB
  | refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) ?_ ?_
  | exact Brownfield.SR.srcR_ret (Brownfield.SR.inR_of_noPrim rfl))

syntax "vrunRSBJ " ident : tactic
macro_rules
  | `(tactic| vrunRSBJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSBJ; try vnorm $h))))

end Brownfield
'''
open(os.path.join(out_dir, 'StepJS.lean'), 'x').write(STEPJS)
print('StepJS.lean: %d lines' % STEPJS.count('\n'))

for stem in ['TypedSv', 'StaticsSv', 'EnvSv', 'TransferSv', 'SrcSv', 'SrcTypedSv']:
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
    if stem == 'SrcSv' and BUDGET_TEXT:
        a = budget_anchor(t, bdecl)
        print('  budget anchor (the docstring\'s first line): %r' % a[:100])
        t = edit(t, a, BUDGET_TEXT + a, 1)
    prov = ('  [row 746 strlcpy stages 1-3, PREDICTIONS-HARDENED-LJ-1: DERIVED from %s.lean by token renames for the HARDENED '
            '(`--poison-join --movechk-formed`) term%s]\n' % (stem, NOTE.get(stem, '')))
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
        print('   ', l[:150])
    open(os.path.join(out_dir, '%s.lean' % out_name), 'x').write(t)
