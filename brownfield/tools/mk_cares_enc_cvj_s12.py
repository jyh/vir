"""STATUS-vir row 738, the 1.11.0 writer's stages 1+2 (PREDICTIONS-HARDENED-EJ-3): derive S2B/TypedEj, StaticsEj, EnvEj, TransferEj
from TypedEv, StaticsEv, EnvEv, TransferEv by ORDERED renames (every token each rename touches is printed), one provenance line per
file, and the hand edits below (each anchor must occur exactly once): `hbyte` on wj_value_typed and wj_value_typed_tight, passed
to the hardened value claims; TypedEj's docstring counts the hardened loads. The 1.11.0 files name their family `wv`/`W` in the
shared namespace Brownfield.S2BS, so the hardened family is `wj`/`Wj` (free in the tree, checked before the pin). Its own check: the
derived text, every token mapped back through an injective per-token inverse, differs from the source only in the lines added or
edited (printed); no plain name survives. Template: tools/mk_cares_fixed_cvj_s12.py.
usage: python3 -I tools/mk_cares_enc_cvj_s12.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('GreenCaresEncCv', 'GreenCaresEncCvJ'), ('CaresEncodeCvProbe', 'CaresEncodeCvjProbe'),
           ('tl_cares_encode_mcv', 'tl_cares_encode_mcvj'), ('cares_p1_cv_', 'cares_p1_cvj_'), ('EV.', 'EJ.'), ('eEv', 'eEj'),
           ('S2B.TypedEv', 'S2B.TypedEj'), ('S2B.StaticsEv', 'S2B.StaticsEj'), ('eTyW', 'eTyWj'), ('Γw', 'Γwj'),
           ('ctlW_', 'ctlWj_'), ('ownW_', 'ownWj_'), ('lift_tyW', 'lift_tyWj'), ('wv', 'wj')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)'
EDITS = {
    'Typed': [('(its 23 loads, six stores', "(its 37 loads (23 and the 14 poison statements' faulting loads at −1), six stores")],
    'Statics': [], 'Env': [],
    'Transfer': [
        ('    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hroom : z + 2 ≤ (Lq : Int))\n',
         '    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hroom : z + 2 ≤ (Lq : Int)) ' + HB + '\n'),
        ('hnz hlab hroom σ σf', 'hnz hlab hroom hbyte σ σf'),
        ('    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)\n',
         '    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq) ' + HB + '\n'),
        ('hnz hlab hOutL σ σf', 'hnz hlab hOutL hbyte σ σf'),
    ],
}
NOTE = {'Transfer': '; then by hand: `hbyte` in wj_value_typed and wj_value_typed_tight',
        'Typed': "; then by hand: WT3's docstring counts the hardened loads"}

def stale(x):
    if any(s in x for s in ['eEv', 'EV.', 'TypedEv', 'StaticsEv', 'EnvEv', 'TransferEv', 'cares_p1_cv_', 'CvProbe', 'ctlW_', 'ownW_']):
        return True
    if 'mcv' in x and 'mcvj' not in x:
        return True
    if 'GreenCaresEncCv' in x and 'GreenCaresEncCvJ' not in x:
        return True
    base = x.split('.')[-1]
    return base.startswith('wv') or base in ('Γw', 'eTyW', 'lift_tyW')

def edit(text, old, new):
    n = text.count(old)
    assert n == 1, 'edit anchor occurs %d times: %r' % (n, old[:90])
    return text.replace(old, new)

for stem in ['Typed', 'Statics', 'Env', 'Transfer']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sEv.lean' % stem)).read()
    print('%sEj.lean' % stem)
    t = src
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(t) if old in x})
        print('  rename %r -> %r: %d in %s' % (old, new, t.count(old), toks))
        t = t.replace(old, new)
    for old, new in EDITS[stem]:
        t = edit(t, old, new)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    for ln in t.splitlines():
        if re.search(r'\bloads?\b', ln):
            print('  NOTE a line naming loads (check it against the hardened term):', ln.strip()[:120])
    prov = ('  [row 738 1.11.0-writer stages 1+2, PREDICTIONS-HARDENED-EJ-3: DERIVED from %sEv.lean by ordered renames for the HARDENED '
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
    open(os.path.join(out_dir, '%sEj.lean' % stem), 'x').write(t)
