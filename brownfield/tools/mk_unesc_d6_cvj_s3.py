"""STATUS-vir row 745, D6's stage 3 (PREDICTIONS-HARDENED-UJ-2): derive S2B/SrcUj and SrcTypedUj from SrcUv and SrcTypedUv by
ORDERED renames (every token each rename touches is printed), one provenance line per file, and the hand edits below (each anchor
must occur exactly the stated number of times): in SrcUj `import Brownfield.S2B.StepJ`, `vrunRSNJ` for `vrunRSN` (21), and (after
bf-584, UJ-2 ADDENDUM 1) one DISCLOSED `set_option maxHeartbeats 400000 in` on y12R alone, at its measured need 214,199. Its own
check: the derived text, every token mapped back through an injective per-token inverse, differs from the source only in the lines
added or edited (printed); no plain name survives. Template: tools/mk_cares_fixed_cvj_s3.py (row 738).
usage: python3 -I tools/mk_unesc_d6_cvj_s3.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('GreenUnescD6Cv', 'GreenUnescD6CvJ'), ('tl_unesc_packed_fixed_mcv', 'tl_unesc_packed_fixed_mcvj'),
           ('unesc_cv_', 'unesc_cvj_'), ('SRCU', 'SRCUJ'), ('UV', 'UJ'), ('eTyU', 'eTyUj'), ('uv', 'uj'), ('Uv', 'Uj')]
EDITS = {
    'Src': [('vrunRSN FatUj_subst', 'vrunRSNJ FatUj_subst', 21),
            ('import Brownfield.GreenUnescD6CvJ\n', 'import Brownfield.GreenUnescD6CvJ\nimport Brownfield.S2B.StepJ\n', 1),
            # UJ-2 ADDENDUM 1 (a DISCLOSED budget, one declaration): y12R timed out at 200000 in bf-584 (block 12 holds a poison
            # statement in each arm of its `o + 1 = 0` test); bf-585 measured its need at 214,199 heartbeats (`#count_heartbeats`,
            # Elab.async off, elaboration + kernel); 400000 is Lean's own suggestion at that reading. No other declaration moves.
            ('/-- Block 12 (if.end24):', '-- row 745 (UJ-2 ADDENDUM 1): a disclosed budget, measured need 214,199 (bf-585)\n'
             'set_option maxHeartbeats 400000 in\n/-- Block 12 (if.end24):', 1)],
    'SrcTyped': [],
}
NOTE = {'Src': '; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, so the 8 poison statements are stepped with no hand step'}


def stale(x):
    return (('GreenUnescD6Cv' in x and 'GreenUnescD6CvJ' not in x) or ('mcv' in x and 'mcvj' not in x) or 'unesc_cv_' in x
            or ('SRCU' in x and 'SRCUJ' not in x) or 'UV' in x or ('eTyU' in x and 'eTyUj' not in x) or 'uv' in x or 'Uv' in x)


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


for stem in ['Src', 'SrcTyped']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sUv.lean' % stem)).read()
    print('%sUj.lean' % stem)
    t = src
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(t) if old in x})
        print('  rename %r -> %r: %d in %s' % (old, new, t.count(old), toks))
        t = t.replace(old, new)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    prov = ('  [row 745 D6 stage 3, PREDICTIONS-HARDENED-UJ-2: DERIVED from %sUv.lean by ordered renames for the HARDENED '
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
    for l in d[:6]:
        print('   ', l[:140])
    open(os.path.join(out_dir, '%sUj.lean' % stem), 'x').write(t)
