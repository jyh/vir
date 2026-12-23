"""STATUS-vir row 745, p1's stage 4a (PREDICTIONS-HARDENED-UPJ-2): derive S2B/X86Upj from X86Up by TOKEN-LEVEL renames (the rules of
tools/mk_unesc_p1_cvj_s123.py, dotted tokens included, plus `unesc_p1_x86_value` → `unesc_p1_x86j_value`; every token a rule
touches is printed; none renamed twice; the stale check is by pattern), one provenance line, and the hand edits below (each anchor
at its stated count): `hbyte` on upj_noFaultPV and unesc_p1_x86j_value, passed at the three uses (unesc_packed_p1_cvj_value,
upj_noFaultPV, upj_value_typed). The `#stmt_id` check against G is kept (the c-ares hardened twins keep theirs). Its own check:
the derived text, every renamed token mapped back, differs from the source only in the lines added or edited (printed).
usage: python3 -I tools/mk_unesc_p1_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/X86Upj.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
WHOLE = [('GreenUnescD6P1CvV', 'GreenUnescD6P1CvJV'), ('UnescD6P1CvProbe', 'UnescD6P1CvjProbe'), ('mcv', 'mcvj'),
         ('unesc_packed_p1_cv_value', 'unesc_packed_p1_cvj_value'), ('unesc_p1_cv_srcInRange', 'unesc_p1_cvj_srcInRange'),
         ('unesc_p1_x86_value', 'unesc_p1_x86j_value')]
RULES = [(re.compile(r'(?<![a-z])up(?![a-z])'), 'upj'), (re.compile(r'Up(?![a-z])'), 'Upj'), (re.compile(r'(?<![A-Z])UP(?![A-Z])'), 'UPJ')]
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)'


def ren_tok(x):
    x = re.sub(r'Γp(?![A-Za-z0-9_])', 'Γpj', x)
    x = re.sub(r'SRCP(?![A-Z])', 'SRCPJ', x)
    for old, new in WHOLE:
        x = x.replace(old, new)
    if x == 'up':
        return x
    for rx, new in RULES:
        x = rx.sub(new, x)
    return x


EDITS = [('    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat)\n    (σ σf : Store)',
          '    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) ' + HB + '\n    (σ σf : Store)', 2),
         ('hseg hnb hSD σ σf', 'hseg hnb hSD hbyte σ σf', 3)]


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


src = open(os.path.join(src_dir, 'Brownfield/S2B/X86Up.lean')).read()
print('X86Upj.lean')
touched = {}


def sub(m):
    y = ren_tok(m.group(0))
    if y != m.group(0):
        touched[m.group(0)] = y
    return y


t = TOK.sub(sub, src)
print('  %d tokens renamed: %s' % (len(touched), sorted(touched)))
again = sorted({x for x in TOK.findall(t) if ren_tok(x) != x and x not in touched.values()})
assert not again, ('would rename again', again)
stale = sorted({x for x in TOK.findall(t) if 'GreenUnescD6P1CvV' in x or 'UnescD6P1CvProbe' in x or ('mcv' in x and 'mcvj' not in x)
                or 'p1_cv_' in x or 'p1_x86_' in x or re.search(r'Γp(?!j)', x) or re.search(r'SRCP(?!J)', x)
                or re.search(r'(?<![a-z])up(?![a-z]|j)', x) or re.search(r'Up(?![a-z]|j)', x) or re.search(r'(?<![A-Z])UP(?![A-Z]|J)', x)})
assert not stale, stale
for old, new, n in EDITS:
    t = edit(t, old, new, n)
prov = ('  [row 745 p1 stage 4a, PREDICTIONS-HARDENED-UPJ-2: DERIVED from X86Up.lean by token renames for the HARDENED '
        '(`--poison-join --movechk-formed`) loop; then by hand: `hbyte` on upj_noFaultPV and unesc_p1_x86j_value, passed at its three uses]\n')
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
open(os.path.join(out_dir, 'X86Upj.lean'), 'x').write(t)
