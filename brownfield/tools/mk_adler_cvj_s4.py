"""STATUS-vir row 748, adler32_z's HARDENED stage 4a (PREDICTIONS-HARDENED-AJ-2): derive S2B/X86Avj from X86Av by
tools/mk_adler_cvj_s123.py's TOKEN-LEVEL renames (its WHOLE and RULES, read from that file's text, plus `adler_x86` →
`adler_x86j`), one provenance line, and the hand edits below (each anchor at its stated count): `hbyte` on avj_noFaultP (passed
to adler_cvj_safe) and adler_x86j (passed to avj_noFaultP and avj_value_typed). X86Av declares no term-independent name (its
`envRel_cap1` is EnvAv's, reached through EnvAvj's import). Its own check: the derived text, every renamed token mapped back,
differs from the source only in the lines added or edited (printed). Template: tools/mk_strlcpy_cvj_s4.py.
usage: python3 -I tools/mk_adler_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/X86Avj.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
gen = open(os.path.join(src_dir, 'tools', 'mk_adler_cvj_s123.py')).read()
WHOLE = eval(re.search(r'^WHOLE = (\[.*?\])\n', gen, re.S | re.M).group(1)) + [('adler_x86', 'adler_x86j')]
RULES = eval(re.search(r'^RULES = (\[.*?\])\n', gen, re.S | re.M).group(1))
HB = eval(re.search(r"^HB = ('.*')$", gen, re.M).group(1))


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
    return bool(re.search(r'GreenAdlerCv(?!J)', x) or 'AdlerCvProbe' in x or re.search(r'tl_adler_cv(?!j)', x)
                or 'adler_cv_' in x or re.search(r'adler_x86(?!j)', x) or re.search(r'Av(?![a-z])', x)
                or re.search(r'(?<![a-z])av(?![a-z])', x) or re.search(r'AV(?![A-Za-z0-9])', x)
                or re.search(r'Γa(?![A-Za-z0-9_])', x) or re.search(r'SRCA(?![A-Z])', x)
                or re.search(r'eTyA(?![A-Za-z0-9_])', x) or re.search(r'(ctl|own)A_', x))


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


EDITS = [
    ('theorem avj_noFaultP (adler b : Int) (len L : Nat) (f : Int → Int) (hlen',
     'theorem avj_noFaultP (adler b : Int) (len L : Nat) (f : Int → Int)\n    ' + HB + '\n    (hlen', 1),
    ('AVJ.adler_cvj_safe adler b len L f ⟨', 'AVJ.adler_cvj_safe adler b len L f hbyte ⟨', 1),
    ('theorem adler_x86j (adler b : Int) (len L : Nat) (f : Int → Int)\n',
     'theorem adler_x86j (adler b : Int) (len L : Nat) (f : Int → Int)\n    ' + HB + '\n', 1),
    ('(avj_noFaultP adler b len L f hlen', '(avj_noFaultP adler b len L f hbyte hlen', 1),
    ('(avj_value_typed adler b L f len', '(avj_value_typed adler b L f hbyte len', 1),
    ('/-- **adler_x86j.** Every terminating', '/-- **adler_x86j.** (Row 748, HARDENED: the plain claim plus `hbyte`, every cell of buf\'s region a byte.)\n'
     '    Every terminating', 1),
]

src = open(os.path.join(src_dir, 'Brownfield/S2B/X86Av.lean')).read()
touched = {}


def sub(m):
    y = ren_tok(m.group(0))
    if y != m.group(0):
        touched[m.group(0)] = y
    return y


t = TOK.sub(sub, src)
print('X86Avj.lean: %d tokens renamed: %s' % (len(touched), sorted(touched)))
again = sorted({x for x in TOK.findall(t) if ren_tok(x) != x and x not in touched.values()})
assert not again, ('would rename again', again)
left = sorted({x for x in TOK.findall(t) if stale(x)})
assert not left, left
for old, new, n in EDITS:
    t = edit(t, old, new, n)
assert t.startswith('/-\n')
t = ('/-\n  [row 748 adler stage 4a, PREDICTIONS-HARDENED-AJ-2: DERIVED from X86Av.lean by token renames for the HARDENED '
     '(`--cap-var --poison-join`) term; then by hand: `hbyte` on avj_noFaultP and adler_x86j, passed at every call]\n' + t[3:])
inv = {}
for a, b in touched.items():
    assert inv.setdefault(b, a) == a, ('rename not injective', b)
back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
     if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
print('  self-check: %d changed line(s) after mapping names back' % len(d))
for l in d:
    print('   ', l[:150])
open(os.path.join(out_dir, 'X86Avj.lean'), 'x').write(t)
