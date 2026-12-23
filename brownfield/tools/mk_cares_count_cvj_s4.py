"""STATUS-vir row 735 stage 4a (PREDICTIONS-HARDENED-KJ-3): derive S2B/X86Kj from the plain count's X86Kv by ORDERED renames
(every token each rename touches is printed), one provenance line, and the hand edits below (each old string must occur exactly the
stated number of times): `hbyte` on kj_noFaultPV and cares_count_x86j_value, passed at its three uses. Its own check: the derived
text, every token mapped back through an injective per-token inverse, differs from the source only in the lines added or edited
(printed); no plain name survives. usage: python3 -I tools/mk_cares_count_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('cares_count_cv_value', 'cares_count_cvj_value'), ('cares_count_x86_value', 'cares_count_x86j_value'),
           ('KV.', 'KJ.'), ('eTyK', 'eTyKj'), ('Γk', 'Γkj'), ('kv', 'kj'), ('Kv', 'Kj')]
STALE = ['cares_count_cv_value', 'cares_count_x86_value', 'KV.', 'kv', 'Kv']
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)'
EDITS = [
    ('    (hK : cntK name fn z < 2 ^ 31)\n', '    (hK : cntK name fn z < 2 ^ 31) ' + HB + '\n', 2),
    ('KJ.cares_count_cvj_value name z Ln fn hz0 hzL hzero hnz hK σ', 'KJ.cares_count_cvj_value name z Ln fn hz0 hzL hzero hnz hK hbyte σ', 1),
    ('kj_noFaultPV name z Ln fn hz0 hzL hzero hnz hK σ', 'kj_noFaultPV name z Ln fn hz0 hzL hzero hnz hK hbyte σ', 1),
    ('kj_value_typed name z Ln fn hz0 hzL hzero hnz hK σ', 'kj_value_typed name z Ln fn hz0 hzL hzero hnz hK hbyte σ', 1),
    ("inside its region and cntK < 2^31.", "inside its region, cntK < 2^31, and every cell of the region is a byte (`hbyte`).", 1),
]

def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, f'edit anchor occurs {n} times (expected {count}): {old[:80]!r}'
    return text.replace(old, new)

src = open(os.path.join(src_dir, 'Brownfield/S2B/X86Kv.lean')).read()
print('X86Kj.lean')
t = src
for old, new in RENAMES:
    toks = sorted({x for x in TOK.findall(t) if old in x})
    print(f'  rename {old!r} -> {new!r}: {t.count(old)} in {toks}')
    t = t.replace(old, new)
for old, new, n in EDITS:
    t = edit(t, old, new, n)
for s in STALE:
    left = sorted({x for x in TOK.findall(t) if s in x})
    assert not left, (s, left)
prov = ('  [row 735 stage 4a, PREDICTIONS-HARDENED-KJ-3: DERIVED from X86Kv.lean by ordered renames for the HARDENED (`--poison-join`) '
        'count; then by hand: `hbyte` on kj_noFaultPV and cares_count_x86j_value, passed at its three uses]\n')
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
open(os.path.join(out_dir, 'X86Kj.lean'), 'x').write(t)
