"""STATUS-vir row 735 stages 1+2 (PREDICTIONS-HARDENED-KJ-1): derive S2B/TypedKj, StaticsKj, EnvKj, TransferKj from the plain
count's TypedKv, StaticsKv, EnvKv, TransferKv by ORDERED renames (every token each rename touches is printed), one provenance line
per file, and the hand edits below (each old string must occur exactly once). Its own check: the derived text, names mapped
back, differs from the source only in the lines this script added or edited (printed per file); no plain name survives.
usage: python3 -I tools/mk_cares_count_cvj_s12.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x': never overwrites)"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('GreenCaresCountCvV', 'GreenCaresCountCvJ'), ('CaresCountCvProbe', 'CaresCountCvjProbe'),
           ('tl_cares_count_mcv', 'tl_cares_count_mcvj'), ('cares_count_cv_value', 'cares_count_cvj_value'),
           ('KV.', 'KJ.'), ('eTyK', 'eTyKj'), ('Γk', 'Γkj'), ('ctlK_', 'ctlKj_'), ('ownK_', 'ownKj_'),
           ('lift_tyK', 'lift_tyKj'), ('kv', 'kj'), ('Kv', 'Kj')]
STALE = ['GreenCaresCountCvV', 'CaresCountCvProbe', 'cares_count_cv_value', 'KV.', 'kv', 'Kv']
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)'

def edit(text, old, new):
    n = text.count(old)
    assert n == 1, f'edit anchor occurs {n} times: {old[:80]!r}'
    return text.replace(old, new)

EDITS = {
    'Typed': [("KT3: the derivation (its seven loads and the `bits 32` return included).",
               "KT3: the derivation (its twelve loads, seven plus the five poison statements' faulting loads at −1, and the `bits 32` return\n  included).")],
    'Statics': [],
    'Env': [],
    'Transfer': [
        ('    (hK : cntK name fn z < 2 ^ 31)\n    (σ σf : Store)', '    (hK : cntK name fn z < 2 ^ 31)\n    ' + HB + '\n    (σ σf : Store)'),
        ('KJ.cares_count_cvj_value name z Ln fn hz0 hzL hzero hnz hK σ', 'KJ.cares_count_cvj_value name z Ln fn hz0 hzL hzero hnz hK hbyte σ'),
        ('no zero before it (NoZ), and cntK < 2^31.', 'no zero before it (NoZ), cntK < 2^31, and `hbyte` (every cell of the region a byte).'),
    ],
}
NOTE = {'Transfer': '; then by hand: `hbyte` in kj_value_typed', 'Typed': '; then by hand: KT3\'s docstring counts the hardened loads'}

for stem in ['Typed', 'Statics', 'Env', 'Transfer']:
    src = open(os.path.join(src_dir, f'Brownfield/S2B/{stem}Kv.lean')).read()
    print(f'{stem}Kj.lean')
    t = src
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(t) if old in x})
        print(f'  rename {old!r} -> {new!r}: {t.count(old)} in {toks}')
        t = t.replace(old, new)
    for old, new in EDITS[stem]:
        t = edit(t, old, new)
    for s in STALE:
        left = sorted({x for x in TOK.findall(t) if s in x})
        assert not left, (stem, s, left)
    prov = (f'  [row 735 stages 1+2, PREDICTIONS-HARDENED-KJ-1: DERIVED from {stem}Kv.lean by ordered renames for the HARDENED '
            f'(`--poison-join`) count{NOTE.get(stem, "")}]\n')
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
    print(f'  self-check: {len(d)} changed line(s) after mapping names back:')
    for l in d:
        print('   ', l[:150])
    open(os.path.join(out_dir, f'{stem}Kj.lean'), 'x').write(t)
