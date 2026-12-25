"""STATUS-vir row 745, D6's stages 1+2 (PREDICTIONS-HARDENED-UJ-1): derive S2B/TypedUj, StaticsUj, EnvUj, TransferUj from TypedUv,
StaticsUv, EnvUv, TransferUv by ORDERED renames (every token each rename touches is printed), one provenance line per file, and
the hand edits below (each anchor must occur exactly once): `hbyte` on uj_value_typed, passed to the hardened value claim. Its own
check: the derived text, every token mapped back through an injective per-token inverse, differs from the source only in the lines
added or edited (printed); no plain name survives. Template: tools/mk_cares_fixed_cvj_s12.py (row 738).
usage: python3 -I tools/mk_unesc_d6_cvj_s12.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('GreenUnescD6Cv', 'GreenUnescD6CvJ'), ('UnescD6CvProbe', 'UnescD6CvjProbe'),
           ('tl_unesc_packed_fixed_mcv', 'tl_unesc_packed_fixed_mcvj'), ('unesc_packed_cv_', 'unesc_packed_cvj_'), ('UV.', 'UJ.'),
           ('eUv', 'eUj'), ('eTyU', 'eTyUj'), ('Γu', 'Γuj'), ('ctlU_', 'ctlUj_'), ('ownU_', 'ownUj_'), ('lift_tyU', 'lift_tyUj'),
           ('uv', 'uj'), ('Uv', 'Uj')]
STALE = ['UnescD6CvProbe', 'unesc_packed_cv_', 'UV.', 'eUv', 'uv', 'Uv']
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)'
EDITS = {
    'Typed': [], 'Statics': [], 'Env': [],
    'Transfer': [
        ('    (hseg : Seg fr Lf ff 0 zs)\n    (σ σf : Store)', '    (hseg : Seg fr Lf ff 0 zs) ' + HB + '\n    (σ σf : Store)'),
        ('hsz hk hne hseg σ σf hP hd hwf', 'hsz hk hne hseg hbyte σ σf hP hd hwf'),
    ],
}
NOTE = {'Transfer': '; then by hand: `hbyte` in uj_value_typed'}


def edit(text, old, new):
    n = text.count(old)
    assert n == 1, 'edit anchor occurs %d times: %r' % (n, old[:90])
    return text.replace(old, new)


def stale(x):
    if 'GreenUnescD6Cv' in x and 'GreenUnescD6CvJ' not in x:
        return True
    if 'mcv' in x and 'mcvj' not in x:
        return True
    if 'eTyU' in x and 'eTyUj' not in x:
        return True
    if 'Γu' in x and 'Γuj' not in x:
        return True
    return any(s in x for s in STALE)


for stem in ['Typed', 'Statics', 'Env', 'Transfer']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sUv.lean' % stem)).read()
    print('%sUj.lean' % stem)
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
        if re.search(r'\b(loads?|stores?)\b', ln):
            print('  NOTE a line naming loads/stores (check it against the hardened term):', ln.strip()[:120])
    prov = ('  [row 745 D6 stages 1+2, PREDICTIONS-HARDENED-UJ-1: DERIVED from %sUv.lean by ordered renames for the HARDENED '
            '(`--poison-join --movechk-formed`) loop%s]\n' % (stem, NOTE.get(stem, '')))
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
    open(os.path.join(out_dir, '%sUj.lean' % stem), 'x').write(t)
