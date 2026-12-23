"""STATUS-vir row 738 fixed-writer stage 4a (PREDICTIONS-HARDENED-FJ-6): derive S2B/X86Fj from X86Fv by ORDERED renames (every token
each rename touches is printed), one provenance line, and the hand edits below (each anchor must occur exactly the stated number of
times): `hbyte` on fj_noFaultPV and cares_fixed_x86j_value, passed at its three uses. Its own check: the derived text, every token
mapped back through an injective per-token inverse, differs from the source only in the lines added or edited (printed); no plain
name survives. usage: python3 -I tools/mk_cares_fixed_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('cares_fixed_cv_value', 'cares_fixed_cvj_value'), ('cares_fixed_x86_value', 'cares_fixed_x86j_value'), ('FV.', 'FJ.'),
           ('eTyE', 'eTyFj'), ('Γe', 'Γfj'), ('fv', 'fj'), ('Fv', 'Fj')]
STALE = ['cares_fixed_cv_value', 'cares_fixed_x86_value', 'FV.', 'eTyE', 'Γe', 'fv', 'Fv']
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)'
EDITS = [('    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int))\n', '    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int)) ' + HB + '\n', 2),
         ('hnz hz64 hroom σ σf', 'hnz hz64 hroom hbyte σ σf', 3)]

def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)

src = open(os.path.join(src_dir, 'Brownfield/S2B/X86Fv.lean')).read()
print('X86Fj.lean')
t = src
for old, new in RENAMES:
    toks = sorted({x for x in TOK.findall(t) if old in x})
    print('  rename %r -> %r: %d in %s' % (old, new, t.count(old), toks))
    t = t.replace(old, new)
for old, new, n in EDITS:
    t = edit(t, old, new, n)
for s in STALE:
    left = sorted({x for x in TOK.findall(t) if s in x})
    assert not left, (s, left)
prov = ('  [row 738 fixed-writer stage 4a, PREDICTIONS-HARDENED-FJ-6: DERIVED from X86Fv.lean by ordered renames for the HARDENED '
        '(`--poison-join --movechk-formed`) writer; then by hand: `hbyte` on fj_noFaultPV and cares_fixed_x86j_value, passed at its three uses]\n')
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
    print('   ', l[:140])
open(os.path.join(out_dir, 'X86Fj.lean'), 'x').write(t)
