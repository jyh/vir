"""STATUS-vir row 738, the 1.11.0 writer's stage 3 (PREDICTIONS-HARDENED-EJ-4): derive S2B/SrcEj and SrcTypedEj from SrcEv and
SrcTypedEv by ORDERED renames (every token each rename touches is printed), one provenance line per file, and the hand edits below
(each anchor must occur exactly the stated number of times): in SrcEj `import Brownfield.S2B.StepJ` and `vrunRSNJ` for `vrunRSN`
(33). The renames are by name, never a bare `EV`/`Ev` (SrcEv's prose says EVERY); the namespace SRCW becomes SRCWJ (free in the
tree, checked before the pin). Its own check: the derived text, every token mapped back through an injective per-token inverse,
differs from the source only in the lines added or edited (printed); no plain name survives. Template: mk_cares_fixed_cvj_s3.py.
usage: python3 -I tools/mk_cares_enc_cvj_s3.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('GreenCaresEncCv', 'GreenCaresEncCvJ'), ('tl_cares_encode_mcv', 'tl_cares_encode_mcvj'),
           ('cares_p1_cv_', 'cares_p1_cvj_'), ('SRCW', 'SRCWJ'), ('Brownfield.EV', 'Brownfield.EJ'), ('FatEv', 'FatEj'),
           ('eEv', 'eEj'), ('ev_chain', 'ej_chain'), ('ev_default', 'ej_default'), ('S2B.SrcEv', 'S2B.SrcEj'),
           ('S2B.TransferEv', 'S2B.TransferEj'), ('eTyW', 'eTyWj'), ('wv', 'wj')]
EDITS = {
    'Src': [('vrunRSN FatEj_subst', 'vrunRSNJ FatEj_subst', 33),
            ('import Brownfield.GreenCaresEncCvJ\n', 'import Brownfield.GreenCaresEncCvJ\nimport Brownfield.S2B.StepJ\n', 1)],
    'SrcTyped': [],
}
NOTE = {'Src': '; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 14 poison statements are stepped with no hand step'}

def stale(x):
    if any(s in x for s in ['FatEv', 'eEv', 'ev_chain', 'ev_default', 'Brownfield.EV', 'SrcEv', 'TransferEv', 'cares_p1_cv_']):
        return True
    if 'mcv' in x and 'mcvj' not in x:
        return True
    if 'GreenCaresEncCv' in x and 'GreenCaresEncCvJ' not in x:
        return True
    if 'SRCW' in x and 'SRCWJ' not in x:
        return True
    if 'eTyW' in x and 'eTyWj' not in x:
        return True
    return x.split('.')[-1].startswith('wv')

def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)

for stem in ['Src', 'SrcTyped']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sEv.lean' % stem)).read()
    print('%sEj.lean' % stem)
    t = src
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(t) if old in x})
        print('  rename %r -> %r: %d in %s' % (old, new, t.count(old), toks))
        t = t.replace(old, new)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    prov = ('  [row 738 1.11.0-writer stage 3, PREDICTIONS-HARDENED-EJ-4: DERIVED from %sEv.lean by ordered renames for the HARDENED '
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
    for l in d[:6]:
        print('   ', l[:140])
    open(os.path.join(out_dir, '%sEj.lean' % stem), 'x').write(t)
