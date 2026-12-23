"""STATUS-vir row 738 fixed-writer stages 1+2 (PREDICTIONS-HARDENED-FJ-4): derive S2B/TypedFj, StaticsFj, EnvFj, TransferFj from
TypedFv, StaticsFv, EnvFv, TransferFv by ORDERED renames (every token each rename touches is printed), one provenance line per file,
and the hand edits below (each anchor must occur exactly once): `hbyte` on fj_value_typed and fj_value_typed_tight, passed to the
hardened value claims. Its own check: the derived text, every token mapped back through an injective per-token inverse, differs
from the source only in the lines added or edited (printed); no plain name survives.
usage: python3 -I tools/mk_cares_fixed_cvj_s12.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('GreenCaresFixedCv', 'GreenCaresFixedCvJ'), ('CaresEncodeFixedCvProbe', 'CaresEncodeFixedCvjProbe'),
           ('tl_cares_encode_fixed_mcv', 'tl_cares_encode_fixed_mcvj'), ('cares_fixed_cv_', 'cares_fixed_cvj_'), ('FV.', 'FJ.'),
           ('eTyE', 'eTyFj'), ('Γe', 'Γfj'), ('ctlE_', 'ctlFj_'), ('ownE_', 'ownFj_'), ('lift_tyE', 'lift_tyFj'), ('fv', 'fj'),
           ('Fv', 'Fj')]
STALE = ['GreenCaresFixedCvV', 'CvProbe', 'cares_fixed_cv_', 'FV.', 'eTyE', 'Γe', 'ctlE_', 'ownE_', 'lift_tyE', 'fv', 'Fv']
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)'
EDITS = {
    'Typed': [('(its 23 loads, six stores', "(its 37 loads (23 and the 14 poison statements' faulting loads at −1), six stores")],
    'Statics': [], 'Env': [],
    'Transfer': [
        ('    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int))\n', '    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int)) ' + HB + '\n'),
        ('hnz hz64 hroom σ σf', 'hnz hz64 hroom hbyte σ σf'),
        ('    (hz64 : z < 2 ^ 64) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)\n',
         '    (hz64 : z < 2 ^ 64) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq) ' + HB + '\n'),
        ('hnz hz64 hOutL σ σf', 'hnz hz64 hOutL hbyte σ σf'),
    ],
}
NOTE = {'Transfer': '; then by hand: `hbyte` in fj_value_typed and fj_value_typed_tight',
        'Typed': "; then by hand: FT3's docstring counts the hardened loads"}

def edit(text, old, new):
    n = text.count(old)
    assert n == 1, 'edit anchor occurs %d times: %r' % (n, old[:90])
    return text.replace(old, new)

for stem in ['Typed', 'Statics', 'Env', 'Transfer']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sFv.lean' % stem)).read()
    print('%sFj.lean' % stem)
    t = src
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(t) if old in x})
        print('  rename %r -> %r: %d in %s' % (old, new, t.count(old), toks))
        t = t.replace(old, new)
    for old, new in EDITS[stem]:
        t = edit(t, old, new)
    for s in STALE:
        left = sorted({x for x in TOK.findall(t) if s in x})
        assert not left, (stem, s, left)
    for ln in t.splitlines():
        if re.search(r'\bloads?\b', ln):
            print('  NOTE a line naming loads (check it against the hardened term):', ln.strip()[:120])
    prov = ('  [row 738 fixed-writer stages 1+2, PREDICTIONS-HARDENED-FJ-4: DERIVED from %sFv.lean by ordered renames for the HARDENED '
            '(`--poison-join --movechk-formed`) writer%s]\n' % (stem, NOTE.get(stem, '')))
    assert t.startswith('/-\n')
    t = '/-\n' + prov + t[3:]
    fwd = {}
    for x in set(TOK.findall(src)):
        y = x
        for old, new in RENAMES:
            y = y.replace(old, new)
        fwd[x] = y
    inv = {}
    for x, y in fwd.items():
        assert inv.setdefault(y, x) == x, ('rename not injective', y, inv[y], x)
    back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
    d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
         if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
    print('  self-check: %d changed line(s) after mapping names back' % len(d))
    for l in d:
        print('   ', l[:150])
    open(os.path.join(out_dir, '%sFj.lean' % stem), 'x').write(t)
