"""STATUS-vir row 745, m2's stage 4a (PREDICTIONS-HARDENED-MJ-2): derive S2B/X86Mj and X86MjV from X86Mv and X86MvV by TOKEN-LEVEL
renames (tools/mk_unesc_m2_cvj_s123.py's rules, plus `unesc_m2_x86` → `unesc_m2_x86j`; every token a rule touches is printed; none
renamed twice; the stale check is by pattern), one provenance line per file, and the hand edits below (each anchor at its stated
count): `hbyte` on mj_noFaultP, unesc_m2_x86j (X86Mj), mj_noFaultPV and unesc_m2_x86j_value (X86MjV), passed at every use. Both
`#stmt_id` checks against G are kept (X86Mv's with its `noallow`). Its own check: the derived text, every renamed token mapped back,
differs from the source only in the lines added or edited (printed).
usage: python3 -I tools/mk_unesc_m2_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
WHOLE = [('GreenUnescM2Cv', 'GreenUnescM2CvJ'), ('UnescM2CvProbe', 'UnescM2CvjProbe'), ('mcv', 'mcvj'), ('unesc_m2_cv_', 'unesc_m2_cvj_'),
         ('unesc_m2_x86', 'unesc_m2_x86j')]
RULES = [(re.compile(r'(?<![a-z])mv(?![a-z])'), 'mj'), (re.compile(r'Mv(?![a-z])'), 'Mj'), (re.compile(r'MV(?![A-Za-z0-9])'), 'MJ'),
         (re.compile(r'Γm(?![A-Za-z0-9_])'), 'Γmj'), (re.compile(r'SRCM(?![A-Z])'), 'SRCMJ'),
         (re.compile(r'eTyM(?![A-Za-z0-9_])'), 'eTyMj'), (re.compile(r'lift_tyM(?![A-Za-z0-9_])'), 'lift_tyMj'),
         (re.compile(r'(ctl|own)M_'), r'\1Mj_')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)'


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
    return bool('unesc_m2_cv_' in x or re.search(r'unesc_m2_x86(?!j)', x) or re.search(r'(?<![a-z])mv(?![a-z])', x)
                or re.search(r'Mv(?![a-z])', x) or re.search(r'MV(?![A-Za-z0-9])', x) or re.search(r'Γm(?![A-Za-z0-9_])', x)
                or re.search(r'eTyM(?![A-Za-z0-9_])', x) or re.search(r'(ctl|own)M_', x))


HZC = '    (hzc : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int))\n'
HU = '    (hU : ((allU fr ff L).length : Int) + 1 ≤ Lu)\n'
EDITS = {
    'X86Mv': [(HZC, HZC + '    ' + HB + '\n', 2), ('ff hzc σ σf hP', 'ff hzc hbyte σ σf hP', 2)],
    'X86MvV': [(HU, HU[:-1] + ' ' + HB + '\n', 2), ('hLz hLn hU σ σf hP', 'hLz hLn hU hbyte σ σf hP', 3)],
}


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


for stem in ['X86Mv', 'X86MvV']:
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
    prov = ('  [row 745 m2 stage 4a, PREDICTIONS-HARDENED-MJ-2: DERIVED from %s.lean by token renames for the HARDENED '
            '(`--poison-join --movechk-formed`) loop; then by hand: `hbyte` on both theorems, passed at every use]\n' % stem)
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
        print('   ', l[:130])
    open(os.path.join(out_dir, '%s.lean' % out_name), 'x').write(t)
