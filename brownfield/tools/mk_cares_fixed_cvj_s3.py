"""STATUS-vir row 738 fixed-writer stage 3 (PREDICTIONS-HARDENED-FJ-5): derive S2B/SrcFj and SrcTypedFj from SrcFv and SrcTypedFv
by ORDERED renames (every token each rename touches is printed), one provenance line per file, and the hand edits below (each
anchor must occur exactly the stated number of times): in SrcFj `import Brownfield.S2B.StepJ` and `vrunRSNJ` for `vrunRSN` (33);
the comment's name of the real file SrcFvProbe.lean is restored after the renames (a file name, not a declaration). Its own check:
the derived text, every token mapped back through an injective per-token inverse, differs from the source only in the lines added
or edited (printed); no plain name survives except that one comment token.
usage: python3 -I tools/mk_cares_fixed_cvj_s3.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('GreenCaresFixedCv', 'GreenCaresFixedCvJ'), ('tl_cares_encode_fixed_mcv', 'tl_cares_encode_fixed_mcvj'),
           ('cares_fixed_cv_', 'cares_fixed_cvj_'), ('SRCE', 'SRCFJ'), ('FV', 'FJ'), ('eTyE', 'eTyFj'), ('fv', 'fj'), ('Fv', 'Fj')]
STALE = ['cares_fixed_cv_', 'SRCE', 'FV', 'eTyE', 'fv', 'Fv']
ALLOWED = {'SrcFvProbe.lean'}
EDITS = {
    'Src': [('vrunRSN FatFj_subst', 'vrunRSNJ FatFj_subst', 33),
            ('import Brownfield.GreenCaresFixedCvJ\n', 'import Brownfield.GreenCaresFixedCvJ\nimport Brownfield.S2B.StepJ\n', 1),
            ('SrcFjProbe.lean', 'SrcFvProbe.lean', 1)],
    'SrcTyped': [],
}
NOTE = {'Src': '; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 14 poison statements are stepped with no hand step'}

def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)

for stem in ['Src', 'SrcTyped']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sFv.lean' % stem)).read()
    print('%sFj.lean' % stem)
    t = src
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(t) if old in x})
        print('  rename %r -> %r: %d in %s' % (old, new, t.count(old), toks))
        t = t.replace(old, new)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    for s in STALE:
        left = sorted({x for x in TOK.findall(t) if s in x} - ALLOWED)
        assert not left, (stem, s, left)
    prov = ('  [row 738 fixed-writer stage 3, PREDICTIONS-HARDENED-FJ-5: DERIVED from %sFv.lean by ordered renames for the HARDENED '
            '(`--poison-join --movechk-formed`) writer%s]\n' % (stem, NOTE.get(stem, '')))
    assert t.startswith('/-\n')
    t = '/-\n' + prov + t[3:]
    fwd = {}
    for x in set(TOK.findall(src)):
        y = x
        for old, new in RENAMES:
            y = y.replace(old, new)
        fwd[x] = y
    fwd['SrcFvProbe.lean'] = 'SrcFvProbe.lean'
    inv = {}
    for x, y in fwd.items():
        assert inv.setdefault(y, x) == x, ('rename not injective', y, inv[y], x)
    back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
    d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
         if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
    print('  self-check: %d changed line(s) after mapping names back' % len(d))
    for l in d[:6]:
        print('   ', l[:140])
    open(os.path.join(out_dir, '%sFj.lean' % stem), 'x').write(t)
