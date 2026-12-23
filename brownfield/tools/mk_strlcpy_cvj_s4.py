"""STATUS-vir row 746, strlcpy's stage 4a (PREDICTIONS-HARDENED-LJ-2): derive S2B/InstSvj and X86Svj from InstSv and X86Sv by
tools/mk_strlcpy_cvj_s123.py's TOKEN-LEVEL renames (plus `strlcpy_x86` → `strlcpy_x86j`), one provenance line per file, and the
hand edits below (each anchor at its stated count): `hbyte` on strlcpy_cvj_compiled (passed to svj_value_typed), svj_noFaultP
(passed to strlcpy_cvj_safe) and strlcpy_x86j (passed to svj_noFaultP and strlcpy_cvj_compiled). Neither plain file declares a
term-independent name, so nothing is imported from the plain twins. Its own check: the derived text, every renamed token mapped back,
differs from the source only in the lines added or edited (printed).
usage: python3 -I tools/mk_strlcpy_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
WHOLE = [('GreenStrlcpyCv', 'GreenStrlcpyCvJ'), ('StrlcpyCvProbe', 'StrlcpyCvjProbe'), ('mcv', 'mcvj'),
         ('strlcpy_cv_', 'strlcpy_cvj_')]
RULES = [(re.compile(r'(?<![a-z])sv(?![a-z])'), 'svj'), (re.compile(r'Sv(?![a-z])'), 'Svj'),
         (re.compile(r'SV(?![A-Za-z0-9])'), 'SVJ'), (re.compile(r'Γs(?![A-Za-z0-9_])'), 'Γsj'),
         (re.compile(r'SRCS(?![A-Z])'), 'SRCSJ'),
         (re.compile(r'eTyS(?![A-Za-z0-9_])'), 'eTySj'), (re.compile(r'lift_tyS(?![A-Za-z0-9_])'), 'lift_tySj'),
         (re.compile(r'(ctl|own)S_'), r'\1Sj_'), (re.compile(r'strlcpy_x86(?![A-Za-z0-9_])'), 'strlcpy_x86j')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Ls : Int) → 0 ≤ fs (s + j) ∧ fs (s + j) ≤ 255)'


def ren_tok(x):
    if x.endswith('.py') or x.endswith('.lean'):
        return x
    for old, new in WHOLE:
        x = x.replace(old, new)
    for rx, new in RULES:
        x = rx.sub(new, x)
    return x


def stale(x):
    if x.endswith('.py') or x.endswith('.lean'):
        return False
    return bool(('GreenStrlcpyCv' in x and 'GreenStrlcpyCvJ' not in x) or 'StrlcpyCvProbe' in x
                or ('mcv' in x and 'mcvj' not in x) or 'strlcpy_cv_' in x
                or re.search(r'(?<![a-z])sv(?![a-z])', x) or re.search(r'Sv(?![a-z])', x)
                or re.search(r'SV(?![A-Za-z0-9])', x) or re.search(r'Γs(?![A-Za-z0-9_])', x) or re.search(r'SRCS(?![A-Z])', x)
                or re.search(r'eTyS(?![A-Za-z0-9_])', x) or re.search(r'strlcpy_x86(?![A-Za-z0-9_])', x))


HL = '(hLn : NoZ s fs L)\n    (σ σf : Store)'
EDITS = {
    'InstSv': [(HL, '(hLn : NoZ s fs L) ' + HB + '\n    (σ σf : Store)', 1),
               ("hLz hLn σ σf hP hd hw a w σ' hs hwv", "hLz hLn hbyte σ σf hP hd hw a w σ' hs hwv", 1)],
    'X86Sv': [('(hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0)\n    (σ σf : Store)',
               '(hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0) ' + HB + '\n    (σ σf : Store)', 1),
              ('hds hLs hnul σ σf hP hd hwf', 'hds hLs hnul hbyte σ σf hP hd hwf', 1),
              (HL, '(hLn : NoZ s fs L) ' + HB + '\n    (σ σf : Store)', 1),
              ('⟨L, hL0, hLL, hLz⟩ σ σf hP hd hw', '⟨L, hL0, hLL, hLz⟩ hbyte σ σf hP hd hw', 1),
              ('hL0 hLL hLz hLn σ σf\n    hP hd hw hpl', 'hL0 hLL hLz hLn hbyte σ σf\n    hP hd hw hpl', 1)],
}
NOTE = {'InstSv': '; then by hand: `hbyte` on strlcpy_cvj_compiled, passed to svj_value_typed',
        'X86Sv': '; then by hand: `hbyte` on svj_noFaultP and strlcpy_x86j, passed at each use'}


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


for stem in ['InstSv', 'X86Sv']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%s.lean' % stem)).read()
    out_name = ren_tok(stem)
    print('%s.lean' % out_name)
    touched = {}

    def sub(m):
        y = ren_tok(m.group(0))
        if y != m.group(0):
            touched[m.group(0)] = y
        return y
    t = TOK.sub(sub, src)
    print('  %d tokens renamed: %s' % (len(touched), sorted(touched)))
    again = sorted({x for x in TOK.findall(t) if ren_tok(x) != x and x not in touched.values()})
    assert not again, (stem, 'would rename again', again)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    prov = ('  [row 746 strlcpy stage 4a, PREDICTIONS-HARDENED-LJ-2: DERIVED from %s.lean by token renames for the HARDENED '
            '(`--poison-join --movechk-formed`) term%s]\n' % (stem, NOTE.get(stem, '')))
    assert t.startswith('/-\n')
    t = '/-\n' + prov + t[3:]
    inv = {}
    for a, b in touched.items():
        assert inv.setdefault(b, a) == a, ('rename not injective', b)
    back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
    d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
         if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
    print('  self-check: %d changed line(s) after mapping names back' % len(d))
    for l in d:
        print('   ', l[:150])
    open(os.path.join(out_dir, '%s.lean' % out_name), 'x').write(t)
