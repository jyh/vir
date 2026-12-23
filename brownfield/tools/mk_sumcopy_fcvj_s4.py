"""STATUS-vir row 743 stage 4a (PREDICTIONS-HARDENED-SJ-3): derive S2B/X86Sfj from X86Sf by ORDERED renames (every token each rename
touches is printed), one provenance line, and NO proof edit: hardened sum_copy's L2 value, typed transfer and in-range claim carry
the plain hypotheses (RESULTS-HARDENED-SJ-0b, SJ-1, SJ-2b), so the x86 composition's statement is the plain one with the names
mapped. Renames: the modules (EnvSf, SrcTypedSf, TransferSf → …Sfj), `SF.` → `SFJ.`, the sum_copy family → `sfj…`/`Γsfj`/
`eTySfj`, `sumcopy_x86` → `sumcopy_x86j`. Its own check: names mapped back through an injective inverse, the derived text differs from
the source only in the provenance line (printed); no plain name survives.
usage: python3 -I tools/mk_sumcopy_fcvj_s4.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/X86Sfj.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
PLAIN = [('S2B.EnvSf', 'S2B.EnvSfj'), ('S2B.SrcTypedSf', 'S2B.SrcTypedSfj'), ('S2B.TransferSf', 'S2B.TransferSfj'), ('eTyF', 'eTySfj')]
RX = [(re.compile(r"(?<![\w'₀-₉])SF\."), 'SFJ.'), (re.compile(r"(?<![\w'₀-₉])Γf(?![\w'₀-₉])"), 'Γsfj'),
      (re.compile(r"(?<![\w'₀-₉])sf(?=[A-Z_])"), 'sfj'), (re.compile(r"(?<![\w'₀-₉])sumcopy_x86(?![\w'₀-₉])"), 'sumcopy_x86j')]


def ren(s):
    for old, new in PLAIN:
        s = s.replace(old, new)
    for rx, new in RX:
        s = rx.sub(new, s)
    return s


src = open(os.path.join(src_dir, 'Brownfield/S2B/X86Sf.lean')).read()
toks = sorted(set(TOK.findall(src)))
changed = sorted({(x, ren(x)) for x in toks if ren(x) != x})
print('X86Sfj.lean: tokens renamed: %d %s' % (len(changed), ' '.join('%s→%s' % c for c in changed)[:900]))
t = ren(src)
for x in set(TOK.findall(t)):
    b = x.split('.')[-1]
    assert not (x.startswith('SF.') or b == 'Γf' or re.match(r'sf[A-Z_]', b) or ('eTyF' in x and 'eTyFj' not in x)
                or re.search(r'(EnvSf|SrcTypedSf|TransferSf)(?!j)', x) or b in ('sumcopy_x86', 'sumcopy_x86.')), x
prov = ('  [row 743 stage 4a, PREDICTIONS-HARDENED-SJ-3: DERIVED from X86Sf.lean by tools/mk_sumcopy_fcvj_s4.py for the HARDENED '
        'sum_copy; renames only]\n')
assert t.startswith('/-\n')
t = '/-\n' + prov + t[3:]
inv = {}
for x in toks:
    y = ren(x)
    assert inv.setdefault(y, x) == x, ('rename not injective', y, inv[y], x)
back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
     if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
print('  self-check: %d changed line(s) after mapping names back' % len(d))
for l in d:
    print('   ', l[:140])
open(os.path.join(out_dir, 'X86Sfj.lean'), 'x').write(t)
