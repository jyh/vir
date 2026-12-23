"""STATUS-vir row 735 stage 3 (PREDICTIONS-HARDENED-KJ-2): derive S2B/SrcKj and SrcTypedKj from the plain count's SrcKv and
SrcTypedKv by ORDERED renames (every token each rename touches is printed), one provenance line per file, and the hand edits below
(each old string must occur exactly the stated number of times). Its own check: the derived text, every token mapped back through
an injective per-token inverse, differs from the source only in the lines added or edited (printed per file); no plain name
survives. usage: python3 -I tools/mk_cares_count_cvj_s3.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('GreenCaresCountCvV', 'GreenCaresCountCvJ'), ('tl_cares_count_mcv', 'tl_cares_count_mcvj'),
           ('cares_count_cv_srcInRange', 'cares_count_cvj_srcInRange'), ('SRCK', 'SRCKJ'), ('KV', 'KJ'),
           ('eTyK', 'eTyKj'), ('kv', 'kj'), ('Kv', 'Kj')]
STALE = ['GreenCaresCountCvV', 'cares_count_cv_', 'KV', 'kv', 'Kv']

def edit(text, old, new, count=1):
    n = text.count(old)
    assert n == count, f'edit anchor occurs {n} times (expected {count}): {old[:80]!r}'
    return text.replace(old, new)

EDITS = {
    'Src': [('vrunRSN FatKj_subst', 'vrunRSNJ FatKj_subst', 11),
            ('import Brownfield.GreenCaresCountCvJ\n', 'import Brownfield.GreenCaresCountCvJ\nimport Brownfield.S2B.StepJ\n', 1)],
    'SrcTyped': [],
}
NOTE = {'Src': '; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the five poison statements are stepped with no hand step'}

for stem in ['Src', 'SrcTyped']:
    src = open(os.path.join(src_dir, f'Brownfield/S2B/{stem}Kv.lean')).read()
    print(f'{stem}Kj.lean')
    t = src
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(t) if old in x})
        print(f'  rename {old!r} -> {new!r}: {t.count(old)} in {toks}')
        t = t.replace(old, new)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    for s in STALE:
        left = sorted({x for x in TOK.findall(t) if s in x})
        assert not left, (stem, s, left)
    prov = (f'  [row 735 stage 3, PREDICTIONS-HARDENED-KJ-2: DERIVED from {stem}Kv.lean by ordered renames for the HARDENED '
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
