"""STATUS-vir row 745, D6's stage 4a (PREDICTIONS-HARDENED-UJ-3): derive S2B/InstUj and X86Uj from InstUv and X86Uv by ORDERED renames
(every token each rename touches is printed), one provenance line per file, and the hand edits below (each anchor must occur exactly
the stated number of times): `hbyte` on unesc_cvj_compiled, uj_noFaultP and unesc_x86j, passed at each use; X86Uj does NOT
redeclare the term-independent `args_of_seg` (it lives in the shared namespace S2BX): it imports X86Uv and uses that one (card
template-twin-namespace). Its own check: the derived text, every token mapped back through an injective per-token inverse, differs
from the source only in the lines added, edited or removed (printed); no plain name survives. Template: tools/mk_cares_fixed_cvj_s4.py.
usage: python3 -I tools/mk_unesc_d6_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('UV.', 'UJ.'), ('unesc_packed_cv_safe', 'unesc_packed_cvj_safe'), ('unesc_cv_compiled', 'unesc_cvj_compiled'),
           ('unesc_x86', 'unesc_x86j'), ('eUv', 'eUj'), ('eTyU', 'eTyUj'), ('Γu', 'Γuj'), ('uv', 'uj'), ('Uv', 'Uj')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)'
ARGS_DECL = ('/-- The value\'s segment hypothesis gives the safety triple\'s argument hypothesis: each Seg cons supplies Args\'s witness. -/\n'
             'theorem args_of_seg {fr : Int} {Lf : Nat} {ff : Int → Int} :\n'
             '    ∀ {o : Int} {zs : List Int}, Seg fr Lf ff o zs → Args fr Lf ff o zs.length\n'
             '  | _, [], _ => trivial\n'
             '  | _, z :: _, ⟨hoz, hzL, hz0, _, hs⟩ => ⟨z, hoz, hzL, hz0, args_of_seg hs⟩\n\n')
EDITS = {
    'Inst': [('    (hseg : Seg fr Lf ff 0 zs)\n    (σ σf : Store)', '    (hseg : Seg fr Lf ff 0 zs) ' + HB + '\n    (σ σf : Store)', 1),
             ("hsz hk hne hseg σ σf hP hd hw a w σ' hs hwv", "hsz hk hne hseg hbyte σ σf hP hd hw a w σ' hs hwv", 1)],
    'X86': [('import Brownfield.S2B.InstUj\n', 'import Brownfield.S2B.InstUj\nimport Brownfield.S2B.X86Uv\n', 1),
            ('  - `args_of_seg`: the VALUE\'s segment hypothesis', '  - `args_of_seg` (X86Uv\'s, imported, not redeclared): the VALUE\'s segment hypothesis', 1),
            (ARGS_DECL, '', 1),
            ('#print axioms Brownfield.S2BX.args_of_seg\n', '', 1),
            ('(hargs : Args fr Lf ff 0 (BitVec.ofInt 64 k).toNat)\n', '(hargs : Args fr Lf ff 0 (BitVec.ofInt 64 k).toNat) ' + HB + '\n', 1),
            ('hsz hk hargs σ σf hP hd hwf', 'hsz hk hargs hbyte σ σf hP hd hwf', 1),
            ('    (hseg : Seg fr Lf ff 0 zs)\n    (σ σf : Store)', '    (hseg : Seg fr Lf ff 0 zs) ' + HB + '\n    (σ σf : Store)', 1),
            ('(by rw [hk]; exact args_of_seg hseg) σ σf hP hd hw', '(by rw [hk]; exact args_of_seg hseg) hbyte σ σf hP hd hw', 1),
            ('hsz hk hne hseg σ σf\n    hP hd hw hpl', 'hsz hk hne hseg hbyte σ σf\n    hP hd hw hpl', 1)],
}
NOTE = {'Inst': '; then by hand: `hbyte` on unesc_cvj_compiled, passed to uj_value_typed',
        'X86': '; then by hand: `hbyte` on uj_noFaultP and unesc_x86j, passed at each use; `args_of_seg` is X86Uv\'s, imported'}


def stale(x):
    return ('UV.' in x or 'unesc_packed_cv_' in x or 'unesc_cv_' in x or ('unesc_x86' in x and 'unesc_x86j' not in x)
            or 'eUv' in x or ('eTyU' in x and 'eTyUj' not in x) or ('Γu' in x and 'Γuj' not in x) or 'uv' in x
            or ('Uv' in x and x not in ('Brownfield.S2B.X86Uv', "X86Uv's")))


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


for stem in ['Inst', 'X86']:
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
    prov = ('  [row 745 D6 stage 4a, PREDICTIONS-HARDENED-UJ-3: DERIVED from %sUv.lean by ordered renames for the HARDENED '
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
