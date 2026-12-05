"""STATUS-vir row 738, the 1.11.0 writer's stage 4a (PREDICTIONS-HARDENED-EJ-5): derive S2B/X86Ej and X86TightEj from X86Ev and
X86TightEv by ORDERED renames (every token each rename touches is printed; the `wv` family by PREFIX only, so the local name `hwv`
stays), one provenance line per file, and the hand edits below (each anchor must occur exactly the stated number of times): `hbyte`
on wj_noFaultPV and cares_p1_x86j_value (X86Ej), on wj_noFaultPVT and cares_p1_x86j_value_tight (X86TightEj), passed at their
three uses each. X86TightEv's prose names its plain twin X86Ev twice (a file, not a declaration); it is kept. Its own check: the
derived text, every token mapped back through an injective per-token inverse, differs from the source only in the lines added or
edited (printed); no plain name survives. Template: tools/mk_cares_fixed_cvj_s4.py (the fixed writer had no tight x86 file).
usage: python3 -I tools/mk_cares_enc_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('cares_p1_cv_value', 'cares_p1_cvj_value'), ('cares_p1_x86_value', 'cares_p1_x86j_value'), ('EV.', 'EJ.'),
           ('eEv', 'eEj'), ('S2B.TransferEv', 'S2B.TransferEj'), ('S2B.SrcTypedEv', 'S2B.SrcTypedEj'), ('S2B.EnvEv', 'S2B.EnvEj'),
           ('eTyW', 'eTyWj'), ('Γw', 'Γwj')]
WV = re.compile(r'(?<![A-Za-z0-9_])wv')   # the family by prefix (qualified names included: `.wv…` has a `.` before it)
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)'
EDITS = {
    'X86': [('    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hroom : z + 2 ≤ (Lq : Int))\n',
             '    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hroom : z + 2 ≤ (Lq : Int)) ' + HB + '\n', 2),
            ('hnz hlab hroom σ σf', 'hnz hlab hroom hbyte σ σf', 3)],
    'X86Tight': [('    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)\n',
                  '    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq) ' + HB + '\n', 2),
                 ('hnz hlab hOutL σ σf', 'hnz hlab hOutL hbyte σ σf', 3)],
}
NOTE = {'X86': 'wj_noFaultPV and cares_p1_x86j_value', 'X86Tight': 'wj_noFaultPVT and cares_p1_x86j_value_tight'}
ALLOWED = {'X86Ev'}

def stale(x):
    if x in ALLOWED:
        return False
    if any(s in x for s in ['eEv', 'EV.', 'TransferEv', 'SrcTypedEv', 'EnvEv', 'cares_p1_cv_value', 'cares_p1_x86_value']):
        return True
    if 'eTyW' in x and 'eTyWj' not in x:
        return True
    if x == 'Γw' or x.startswith('Γw.'):
        return True
    return x.split('.')[-1].startswith('wv')

def ren(s):
    for old, new in RENAMES:
        s = s.replace(old, new)
    return WV.sub('wj', s)

def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)

for stem in ['X86', 'X86Tight']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sEv.lean' % stem)).read()
    print('%sEj.lean' % stem)
    t = src
    for old, new in RENAMES:
        toks = sorted({x for x in TOK.findall(t) if old in x})
        print('  rename %r -> %r: %d in %s' % (old, new, t.count(old), toks))
        t = t.replace(old, new)
    toks = sorted({x for x in TOK.findall(t) if WV.search(x)})
    print("  rename prefix 'wv' -> 'wj': %d in %s" % (len(WV.findall(t)), toks))
    t = WV.sub('wj', t)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    prov = ('  [row 738 1.11.0-writer stage 4a, PREDICTIONS-HARDENED-EJ-5: DERIVED from %sEv.lean by ordered renames for the HARDENED '
            '(`--poison-join --movechk-formed`) writer; then by hand: `hbyte` on %s, passed at its three uses]\n' % (stem, NOTE[stem]))
    assert t.startswith('/-\n')
    t = '/-\n' + prov + t[3:]
    fwd = {x: ren(x) for x in set(TOK.findall(src))}
    inv = {}
    for x, y in fwd.items():
        assert inv.setdefault(y, x) == x, ('rename not injective', y, inv[y], x)
    back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
    d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
         if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
    print('  self-check: %d changed line(s) after mapping names back' % len(d))
    for l in d:
        print('   ', l[:140])
    open(os.path.join(out_dir, '%sEj.lean' % stem), 'x').write(t)
