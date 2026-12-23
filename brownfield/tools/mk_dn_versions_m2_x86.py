#!/usr/bin/env python3
"""mk_dn_versions_m2_x86.py — STATUS-vir row 881, step X of PRICE-MUSL-M2-VERSIONS-V112: the version theorem at x86 for the
agent-written musl fix M2 and upstream's v1.1.2, GENERATED from the two x86 statements, never retyped (B1's form,
tools/mk_sudo_b1_x86j_s4.py's Item5X86Bj, row 770).

usage: python3 -I tools/mk_dn_versions_m2_x86.py     writes Brownfield/S2B/X86VersionsDnM2.lean and the red
                                                     attempts/X86VersionsDnM2Red.lean (both opened 'x'); prints the red's site

DERIVED (refuse, rc 2, on any mismatch):
- the binder groups of S2B/X86Dn.lean's `dn_x86j_value` and S2B/X86DnM2.lean's `dnM2_x86j_value` (top-level bracket groups up
  to the conclusion's `∀ a σ' w`). The COMMON groups (the input, the store, the regions) must be byte-identical in both. The
  LAYOUT groups (the x86 code, its layout, the driver call) must name the same binders in both, in the same order; they are
  renamed with ₁ (v1.1.2) and ₂ (M2), as in B1's form. M2's extra binders n, r, hSpec are discharged, never stated:
  n := (en + 1) / 2, r := v1.1.2's spec value, hSpec := row 880's `dnSpecM2_of_dnSpec … hW`;
- one new binder `hW : DNS.dnBack2 (msgOf base fb en) en src space = true` after hBytes;
- the conclusion: v1.1.2's (renamed ₁) ∧ M2's (renamed ₂, its one `r.1` replaced by v1.1.2's spec value's `.1`);
- the proof: both theorems applied to their explicit binders in order;
- the RED: the same file without hW, the domain discharged by `decide` (false on a free input: ONE error expected there).
"""
import os
import re
import sys

BF = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OPEN_BR = {'(': ')', '[': ']', '{': '}', '⟨': '⟩'}
COMMON = ['en', 'src', 'space', 'base', 'dest', 'Lb', 'Ld', 'fb', 'gd', 'hB1', 'hSpaceOK', 'hMsgLen', 'hBytes', 'σ', 'σf', 'hP',
          'hd', 'hwf', 'hpl', 'hcl', 'hbR', 'hdR']
M2_ONLY = ['n', 'r', 'hSpec']
SPEC = '(DNS.dnSpec (msgOf base fb en) en src space)'
HW = '(hW : DNS.dnBack2 (msgOf base fb en) en src space = true)'
HSPEC = '(DNS.dnSpecM2_of_dnSpec _ en src space hB1.2.1 hW)'
CONCL = " :\n    ∀ a σ' w"


def refuse(msg):
    print('mk_dn_versions_m2_x86: REFUSED, ' + msg)
    sys.exit(2)


def group_end(text, i):
    stack = []
    for j in range(i, len(text)):
        c = text[j]
        if c in OPEN_BR:
            stack.append(OPEN_BR[c])
        elif stack and c == stack[-1]:
            stack.pop()
            if not stack:
                return j + 1
    refuse('unbalanced group at %d' % i)


def groups_of(text):
    """[(text, names, explicit)] for each top-level bracket group; anything else between groups must be whitespace."""
    out, i = [], 0
    while i < len(text):
        c = text[i]
        if c.isspace():
            i += 1
            continue
        if c not in '({':
            refuse('non-binder text %r' % text[i:i + 30])
        j = group_end(text, i)
        inner, k = text[i + 1:j - 1], 0
        while k < len(inner):
            if inner[k] in OPEN_BR:
                k = group_end(inner, k)
                continue
            if inner.startswith(' : ', k):
                break
            k += 1
        out.append((text[i:j], inner[:k].split(), c == '('))
        i = j
    return out


def stmt(rel, name):
    text = open(os.path.join(BF, rel), encoding='utf-8').read()
    if text.count('theorem %s ' % name) != 1:
        refuse('%s: theorem %s found %d times' % (rel, name, text.count('theorem %s ' % name)))
    h0 = text.index('theorem %s ' % name)
    c0 = text.index(CONCL, h0)
    e0 = text.index(' := by', c0)
    opens = re.findall(r'^open .*$', text[:h0], re.M)
    return groups_of(text[h0 + len('theorem %s ' % name):c0]), text[c0 + len(' :\n    '):e0], opens


def rename(text, names, sub):
    for n in sorted(names, key=len, reverse=True):
        text = re.sub(r'(?<![\w.])' + re.escape(n) + r'(?![\w])', n + sub, text)
    return text


def main():
    g1, c1, o1 = stmt('Brownfield/S2B/X86Dn.lean', 'dn_x86j_value')
    g2, c2, o2 = stmt('Brownfield/S2B/X86DnM2.lean', 'dnM2_x86j_value')
    if o1 != o2:
        refuse('the two files open different namespaces')
    com1 = [g for g in g1 if set(g[1]) <= set(COMMON)]
    com2 = [g for g in g2 if set(g[1]) <= set(COMMON)]
    if [g[0] for g in com1] != [g[0] for g in com2] or sum((g[1] for g in com1), []) != COMMON:
        refuse('the common groups differ or are not the common binders in order')
    lay1 = [g for g in g1 if not set(g[1]) & set(COMMON)]
    lay2 = [g for g in g2 if not set(g[1]) & set(COMMON + M2_ONLY)]
    m2x = [g for g in g2 if set(g[1]) & set(M2_ONLY)]
    if sum((g[1] for g in m2x), []) != M2_ONLY or len(com1) + len(lay1) != len(g1) or len(com2) + len(lay2) + len(m2x) != len(g2):
        refuse('a group mixes common, layout and M2-only binders')
    names = sum((g[1] for g in lay1), [])
    if names != sum((g[1] for g in lay2), []):
        refuse('the layout binders differ: %r vs %r' % (names, sum((g[1] for g in lay2), [])))
    if len(re.findall(r'(?<![\w.])r\.1(?![\w])', c2)) != 1:
        refuse("M2's conclusion does not carry exactly one r.1")
    c2v = re.sub(r'(?<![\w.])r\.1(?![\w])', SPEC + '.1', c2)
    if re.search(r'(?<![\w.])(n|r|hSpec)(?![\w])', c2v):
        refuse("M2's conclusion still names n, r or hSpec")
    i_hb = [k for k, g in enumerate(com1) if g[1] == ['hBytes']]
    if len(i_hb) != 1:
        refuse('hBytes group: %d' % len(i_hb))
    binders = [g[0] for g in com1[:i_hb[0] + 1]] + [HW] + [g[0] for g in com1[i_hb[0] + 1:]]
    binders += [rename(g[0], names, '₁') for g in lay1] + [rename(g[0], names, '₂') for g in lay2]
    concl = '(' + rename(c1, names, '₁') + ') ∧\n    (' + rename(c2v, names, '₂') + ')'
    arg = {'n': '((en + 1) / 2).toNat', 'r': SPEC, 'hSpec': HSPEC}
    args1 = [n if n in COMMON else n + '₁' for g in g1 if g[2] for n in g[1]]
    args2 = ['(%s)' % arg[n] if n in arg else (n if n in COMMON else n + '₂') for g in g2 if g[2] for n in g[1]]
    head = '''/-
  STATUS-vir row 881, step X of PRICE-MUSL-M2-VERSIONS-V112 (PREDICTIONS-DN-M2-VERSIONS-X86; GENERATED by
  tools/mk_dn_versions_m2_x86.py, do not edit): the version theorem at x86 for the agent-written musl fix M2 and upstream's
  v1.1.2. On every input inside row 880's BACK2 (`DNS.dnBack2`), every terminating source run of v1.1.2's typed instance and
  every terminating source run of M2's are matched by their compiled x86 code (each through G, at its own layout: ₁ for
  v1.1.2, ₂ for M2) returning v1.1.2's spec value, or take the resource exit. Both x86 statements applied, never retyped; M2's
  spec premise is row 880's `dnSpecM2_of_dnSpec` at v1.1.2's own iteration count.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.S2B.X86Dn
import Brownfield.S2B.X86DnM2
import Brownfield.DnVersionsM2V112

namespace Brownfield.S2BX
%(OPENS)s

/-- **dn_versions_m2_v112_x86j.** M2 and v1.1.2 at x86: inside BACK2, every terminating run of v1.1.2's compiled code and of
    M2's (each through G, at its own x86 layout) returns v1.1.2's spec value, or takes the resource exit. -/
theorem dn_versions_m2_v112_x86j %(BINDERS)s :
    %(CONCL)s :=
  ⟨dn_x86j_value %(ARGS1)s,
    dnM2_x86j_value %(ARGS2)s⟩

end Brownfield.S2BX

#print axioms Brownfield.S2BX.dn_versions_m2_v112_x86j
''' % dict(OPENS='\n'.join(o1), BINDERS='\n    '.join(binders), CONCL=concl, ARGS1=' '.join(args1), ARGS2=' '.join(args2))
    red = head.replace('\n    ' + HW, '', 1)
    if red == head or red.count('hW)') != 1:
        refuse('red: the hW binder or its one use not found')
    red = red.replace('hB1.2.1 hW)', 'hB1.2.1 (by decide))')
    red = red.replace('(PREDICTIONS-DN-M2-VERSIONS-X86; GENERATED by\n  tools/mk_dn_versions_m2_x86.py, do not edit)',
                      '(PREDICTIONS-DN-M2-VERSIONS-X86) RED, GENERATED by\n  tools/mk_dn_versions_m2_x86.py: the theorem WITHOUT the '
                      'domain premise hW, the domain discharged by `decide` on a free input)', 1)
    if 'RED, GENERATED' not in red:
        refuse('red header not replaced')
    for rel, text in (('Brownfield/S2B/X86VersionsDnM2.lean', head), ('attempts/X86VersionsDnM2Red.lean', red)):
        with open(os.path.join(BF, rel), 'x', encoding='utf-8') as f:
            f.write(text)
        print('wrote %s: %d lines' % (rel, text.count('\n')))
    lines = red.split('\n')
    site = [(k + 1, l.index('decide')) for k, l in enumerate(lines) if 'hB1.2.1 (by decide))' in l]
    print('layout binders renamed (%d): %s' % (len(names), ' '.join(names)))
    print("red decide at (line, Lean's 0-based codepoint column):", site)
    return 0


if __name__ == '__main__':
    sys.exit(main())
