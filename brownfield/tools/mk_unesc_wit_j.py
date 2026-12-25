#!/usr/bin/env python3
"""mk_unesc_wit_j.py — STATUS-vir row 745 (PREDICTIONS-HARDENED-WUJ-1): from row 744's plain witness Brownfield/S2B/X86WitUn.lean,
GENERATE
  * Brownfield/S2B/X86WitUnj.lean: the HARDENED twin — X86WitUn's sections from `/-! ### the code facts` to `end Brownfield.S2BX`,
    in namespace Brownfield.S2BXJ with `open Brownfield.S2BX` (card template-twin-namespace), the SOURCE facts (segUn, noBugUn,
    sdUn, uUm, zcUm, …) and the store reused from X86WitUn by import, `hbyteZ` (the byte premise at "a") reused from X86WitZj;
    token renames: the terms (eTyU/Γu, eTyUp/Γp, eTyM/Γm → their j twins), the x86 theorems (→ the hardened ones), and EVERY
    declaration of the section (a `j` after its Un/Up/Um tag); the `unesc_x86_of_gen` example DROPPED (no hardened twin); the
    three exact byte counts replaced by bf-609's readings; `hbyteZ` inserted after the argument each hardened theorem's `hbyte`
    follows; the tail lines that name a section declaration requalified;
  * attempts/X86WitUnjMutB.lean: the red, X86WitUnj with ONE change, `bytesUmj_lt`'s bound 2 ^ 40 → 2 ^ 16 (row 744's red);
and print the red's predicted site (line:column of the `decide` after `rw [bytesUmj_eq];`, codepoints).
usage: python3 -I tools/mk_unesc_wit_j.py [--dry DIR]   (run from brownfield/)
Refusals (rc 2): a section marker missing; an edit anchor not at its stated count; a section declaration not renamed; a plain
term or theorem token surviving. Renames are token-bounded (no identifier character or ' on either side; a preceding `.` is
allowed). LIMITS: text renames, not elaboration; whether the outputs build is the build's question, not this tool's."""
import os
import re
import sys

SRC = 'Brownfield/S2B/X86WitUn.lean'
OUT_J = 'Brownfield/S2B/X86WitUnj.lean'
OUT_R = 'attempts/X86WitUnjMutB.lean'
# bf-609's readings (attempts/X86WitUnjProbe.lean): the hardened terms' exact byte counts at ilen15 / base0
BYTES = [('= 872780 :=', '= 905676 :=', 1), ('= 429671 :=', '= 453625 :=', 1), ('= 227999 :=', '= 249855 :=', 1)]
TERMS = [('eTyUp', 'eTyUpj'), ('eTyU', 'eTyUj'), ('eTyM', 'eTyMj'), ('Γu', 'Γuj'), ('Γp', 'Γpj'), ('Γm', 'Γmj'),
         ('unesc_x86_vT', 'unesc_x86j_vT'), ('unesc_item5_x86', 'unesc_item5_x86j'), ('unesc_p1_x86_value', 'unesc_p1_x86j_value'),
         ('unesc_m2_x86_value', 'unesc_m2_x86j_value'), ('unesc_m2_x86', 'unesc_m2_x86j'), ('unesc_x86', 'unesc_x86j')]
HB = [('segUn σSc', 'segUn hbyteZ σSc', 2), ('segUn sdUn σSc', 'segUn sdUn hbyteZ σSc', 1),
      ('noBugUn sdUn σSc', 'noBugUn sdUn hbyteZ σSc', 3), ('zcUm σSc', 'zcUm hbyteZ σSc', 2), ('uUm σSc', 'uUm hbyteZ σSc', 1)]
MUT = ('(lower2T Γmj (eTyMj 4) []).1) < 2 ^ 40 := by\n  rw [bytesUmj_eq]; decide',
       '(lower2T Γmj (eTyMj 4) []).1) < 2 ^ 16 := by\n  rw [bytesUmj_eq]; decide')
HEADER = '''/-
  [row 745, PREDICTIONS-HARDENED-WUJ-1: GENERATED from X86WitUn.lean's code-fact, run, example and main-side sections by
  tools/mk_unesc_wit_j.py]
  CLOSED applications of the HARDENED sudo family (row 745: each theorem its plain twin plus the byte premise `hbyte`) at row
  744's input: fr = p0Z holds "a" packed as one argument (Lf = 2, zs = [1], k = 1), ua = pbSc the 16-cell zero region, size = 4,
  on X86WitSt's machine. Reused by import: X86WitUn's source facts and X86WitSf's store/layout, and X86WitZj's `hbyteZ` (the two
  cells 97 and 0). Re-derived here for the hardened terms (p2 `eTyUj 4 1`, p1 `eTyUpj 4 1`, m2 `eTyMj 4`): the code facts (exact
  byte counts 905,676 / 453,625 / 249,855 by bf-609), the source runs (run₂ returns at 207 / 133 / 79), six `example`s (no
  `unesc_x86_of_gen` twin), per term the closed application, the walk (least fuel 225 / 151 / 96; 2000 given) and the main side.
  The red is attempts/X86WitUnjMutB.lean (`bytesUmj_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitUn
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Uj
import Brownfield.S2B.X86Upj
import Brownfield.S2B.Item5X86Upj
import Brownfield.S2B.X86Mj
import Brownfield.S2B.X86MjV

namespace Brownfield.S2BXJ
'''


def die(msg):
    print('mk_unesc_wit_j: REFUSED: ' + msg, file=sys.stderr)
    sys.exit(2)


def tok_re(t):
    return re.compile(r"(?<![\w'])" + re.escape(t) + r"(?![\w'])")


def edit(text, old, new, count):
    n = text.count(old)
    if n != count:
        die('anchor %r occurs %d times (expected %d)' % (old[:60], n, count))
    return text.replace(old, new)


def gen():
    src = open(SRC, encoding='utf-8').read()
    lines = src.split('\n')
    try:
        i0 = next(i for i, l in enumerate(lines) if l.startswith('/-! ### the code facts'))
        i1 = next(i for i, l in enumerate(lines) if l == 'end Brownfield.S2BX')
        opens = [l for l in lines[:i0] if l.startswith('open ')]
    except StopIteration:
        die('a section marker is missing in ' + SRC)
    sec = '\n'.join(lines[i0:i1])
    # drop the unesc_x86_of_gen example (no hardened twin): from its `example :=` line to the blank line after it
    m = re.search(r'\nexample := unesc_x86_of_gen .*?\n\n', sec, re.S)
    if not m:
        die('the unesc_x86_of_gen example is missing')
    sec = sec[:m.start()] + '\n' + sec[m.end():]
    if 'unesc_x86_of_gen' in sec:
        die('unesc_x86_of_gen survives')
    decls = re.findall(r'^(?:theorem|def) (\S+)', sec, re.M)
    dmap = {}
    for d in decls:
        new = re.sub(r'(Un|Up|Um)(?=(_|$))', r'\1j', d)
        if new == d:
            die('declaration %r is not renamed' % d)
        dmap[d] = new
    # theorem renames inside declaration names (unesc_x86_closedUn -> unesc_x86j_closedUnj)
    for d in list(dmap):
        nm = dmap[d]
        for old, nw in TERMS[6:]:
            if nm.startswith(old + '_') and not nm.startswith(nw):
                nm = nw + nm[len(old):]
                break
        dmap[d] = nm
    for d, nw in sorted(dmap.items(), key=lambda kv: -len(kv[0])):
        sec = tok_re(d).sub(nw, sec)
    for old, nw in TERMS:
        sec = tok_re(old).sub(nw, sec)
    for old, new, n in BYTES + HB:
        sec = edit(sec, old, new, n)
    for old, _ in TERMS:
        if tok_re(old).search(sec):
            die('a plain token survives: %r' % old)
    for d in dmap:
        if tok_re(d).search(sec):
            die('a plain declaration name survives: %r' % d)
    tail = []
    for l in lines[i1 + 1:]:
        mm = re.match(r'#(?:check @|print axioms )Brownfield\.S2BX\.(\S+)$', l)
        if mm and mm.group(1) in dmap:
            tail.append(l.replace('Brownfield.S2BX.' + mm.group(1), 'Brownfield.S2BXJ.' + dmap[mm.group(1)]))
    out = HEADER + '\n'.join(opens) + '\nopen Brownfield.S2BX\n\n' + sec + '\nend Brownfield.S2BXJ\n\n' + '\n'.join(tail) + '\n'
    return out, dmap


def main(argv):
    dry = argv[argv.index('--dry') + 1] if '--dry' in argv else None
    j, dmap = gen()
    print('declarations renamed: %d' % len(dmap))
    for d in sorted(dmap):
        print('  %s -> %s' % (d, dmap[d]))
    if j.count(MUT[0]) != 1:
        die('the red needle occurs %d times' % j.count(MUT[0]))
    red = '-- MUTANT (row 745, WUJ-1 red): X86WitUnj with bytesUmj_lt\'s bound 2 ^ 40 -> 2 ^ 16\n' + j.replace(MUT[0], MUT[1])
    rl = red.split('\n')
    k = next(i for i, l in enumerate(rl) if l.startswith('theorem bytesUmj_lt '))
    print('red site (attempts/X86WitUnjMutB.lean): :%d:%d' % (k + 2, rl[k + 1].find('decide')))
    for p, t in ((OUT_J, j), (OUT_R, red)):
        dest = os.path.join(dry, p) if dry else p
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, 'w' if dry else 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines)' % (dest, t.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
