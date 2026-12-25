"""STATUS-vir row 745, the version theorem hardened (PREDICTIONS-HARDENED-VUJ-1): derive S2B/Item5X86Upj from Item5X86Up by an EXACT
TOKEN MAP over the body (both families: D6's `eTyU`/`Γu`/`uvTr` → `eTyUj`/`Γuj`/`ujTr`, p1's `eTyUp`/`Γp`/`upTr` → `eTyUpj`/`Γpj`/
`upjTr`, the x86 theorems and the two modules; every mapped token is printed; a token of the map's domain surviving is refused),
the source's header comment left as written below one provenance line, and the hand edits below (each anchor at its stated
count): `hbyte` on unesc_x86j_vT and unesc_item5_x86j, passed at the three uses (unesc_x86j, unesc_p1_x86j_value, unesc_x86j_vT).
usage: python3 -I tools/mk_unesc_item5_x86j.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/Item5X86Upj.lean opened 'x')"""
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
MAP = {'eTyU': 'eTyUj', 'Γu': 'Γuj', 'uvTr': 'ujTr', 'eTyUp': 'eTyUpj', 'Γp': 'Γpj', 'upTr': 'upjTr',
       'unesc_x86': 'unesc_x86j', 'unesc_x86_vT': 'unesc_x86j_vT', 'unesc_item5_x86': 'unesc_item5_x86j',
       'unesc_p1_x86_value': 'unesc_p1_x86j_value',
       'Brownfield.S2B.X86Up': 'Brownfield.S2B.X86Upj', 'Brownfield.S2B.X86Uv': 'Brownfield.S2B.X86Uj',
       'Brownfield.S2BX.unesc_x86_vT': 'Brownfield.S2BX.unesc_x86j_vT',
       'Brownfield.S2BX.unesc_item5_x86': 'Brownfield.S2BX.unesc_item5_x86j'}
HB = '(hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)'
EDITS = [('    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat)\n    (σ σf : Store)',
          '    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) ' + HB + '\n    (σ σf : Store)', 2),
         ('hne hseg σ σf hP', 'hne hseg hbyte σ σf hP', 1),
         ('hseg hnb hSD σ σf hP', 'hseg hnb hSD hbyte σ σf hP', 1),
         ('hne hseg hSD σ σf hP', 'hne hseg hSD hbyte σ σf hP', 1)]


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


src = open(os.path.join(src_dir, 'Brownfield/S2B/Item5X86Up.lean')).read()
assert src.startswith('/-\n')
k = src.index('-/\n') + 3
head, body = src[:k], src[k:]
touched = {}


def sub(m):
    y = MAP.get(m.group(0), m.group(0))
    if y != m.group(0):
        touched[m.group(0)] = touched.get(m.group(0), 0) + 1
    return y


body = TOK.sub(sub, body)
print('Item5X86Upj.lean: mapped', sorted(touched.items()))
left = sorted({x for x in TOK.findall(body) if x in MAP})
assert not left, ('a plain token survives', left)
for old, new, n in EDITS:
    body = edit(body, old, new, n)
prov = ('  [row 745, PREDICTIONS-HARDENED-VUJ-1: DERIVED from Item5X86Up.lean by tools/mk_unesc_item5_x86j.py for the HARDENED '
        '(`--poison-join --movechk-formed`) p1 and D6 (X86Upj, X86Uj): an exact token map over the body (this header is the '
        'source\'s, unedited), and `hbyte` on unesc_x86j_vT and unesc_item5_x86j, passed at its three uses]\n')
out = '/-\n' + prov + head[3:] + body
open(os.path.join(out_dir, 'Item5X86Upj.lean'), 'x').write(out)
print('hbyte', out.count('hbyte'))
