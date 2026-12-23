#!/usr/bin/env python3
"""mk_strlcpy_wit_j.py — STATUS-vir row 746 (PREDICTIONS-HARDENED-LJ-3): from row 744's plain witness Brownfield/S2B/X86WitSt.lean,
GENERATE
  * Brownfield/S2B/X86WitSvj.lean: the HARDENED twin — X86WitSt's sections from `/-! ### the code facts` to `end Brownfield.S2BX`,
    in namespace Brownfield.S2BXJ with `open Brownfield.S2BX` (card template-twin-namespace); the machine (`cpuSt`,
    `driverCall_st`, …) and the term-independent source facts `hdsRSt`, `hdsSt` reused from X86WitSt by import (their two
    declarations dropped from the copy), `hbyteZ` (the byte premise at "a") reused from X86WitZj; token renames: the term
    (`eTyS`/`Γs` → `eTySj`/`Γsj`), the x86 theorem (`strlcpy_x86` → `strlcpy_x86j`) and EVERY declaration of the copy (a `j` after
    its `St` tag); the `strlcpy_x86_of_gen` example DROPPED (no hardened twin); the exact byte count replaced by bf-620's reading;
    `hbyteZ` inserted after `hnzZ` (the argument `hbyte` follows); the tail lines that name a renamed declaration requalified;
  * attempts/X86WitSvjMutB.lean: the red, X86WitSvj with ONE change, `bytesStj_lt`'s bound 2 ^ 40 → 2 ^ 16 (rows 744/745's red);
and print the red's predicted site (line:column of the `decide` after `rw [bytesStj_eq];`, codepoints).
usage: python3 -I tools/mk_strlcpy_wit_j.py [--dry DIR]   (run from brownfield/)
Refusals (rc 2): a section marker missing; an edit anchor not at its stated count; a copied declaration not renamed; a plain term
or theorem token surviving. Renames are token-bounded (no identifier character or ' on either side; a preceding `.` is allowed).
LIMITS: text renames, not elaboration; whether the outputs build is the build's question, not this tool's."""
import os
import re
import sys

SRC = 'Brownfield/S2B/X86WitSt.lean'
OUT_J = 'Brownfield/S2B/X86WitSvj.lean'
OUT_R = 'attempts/X86WitSvjMutB.lean'
# bf-620's reading (attempts/X86WitSvjProbe.lean): the hardened term's exact byte count at ilen15 / base0 (the plain 448,338
# reproduced beside it)
BYTES = [('= 448338 :=', '= 462026 :=', 1)]
TERMS = [('eTyS', 'eTySj'), ('Γs', 'Γsj'), ('strlcpy_x86', 'strlcpy_x86j')]
KEEP = ['hdsRSt', 'hdsSt']   # term-independent: reused from X86WitSt, not redeclared
HB = [('hnzZ σSc', 'hnzZ hbyteZ σSc', 2)]
MUT = ('(lower2T Γsj (eTySj 4) []).1) < 2 ^ 40 := by\n  rw [bytesStj_eq]; decide',
       '(lower2T Γsj (eTySj 4) []).1) < 2 ^ 16 := by\n  rw [bytesStj_eq]; decide')
HEADER = '''/-
  [row 746, PREDICTIONS-HARDENED-LJ-3: GENERATED from X86WitSt.lean's code-fact, run, example and main-side sections by
  tools/mk_strlcpy_wit_j.py]
  A CLOSED application of the HARDENED strlcpy (row 746: `strlcpy_x86j`, its plain twin plus the byte premise `hbyte`) at row
  744's input: src "a" at p0Z (Ls = 2, strlen L = 1), dst the 16-cell zero region at pbSc (Ld = 16), dsize = 4, on X86WitSt's
  machine. Reused by import: X86WitSt's machine (`cpuSt`, `driverCall_st`) and source facts (`hdsRSt`, `hdsSt`), X86WitSf's
  store and layout, and X86WitZj's `hbyteZ` (the two cells 97 and 0). Re-derived here for the hardened term `eTySj 4`: the code
  facts (an exact count, 462,026 bytes by bf-620, then the bound), the source run (run₂ returns at step 118, by bf-620), the
  `example` (no `strlcpy_x86_of_gen` twin), the closed application, the walk (least fuel 130 by bf-620; 2000 given) and the main
  side. The red is attempts/X86WitSvjMutB.lean (`bytesStj_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitSt
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Svj

namespace Brownfield.S2BXJ
'''


def die(msg):
    print('mk_strlcpy_wit_j: REFUSED: ' + msg, file=sys.stderr)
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
    # drop the strlcpy_x86_of_gen example (no hardened twin): from its `example :=` line to the blank line after it
    m = re.search(r'\nexample := strlcpy_x86_of_gen .*?\n\n', sec, re.S)
    if not m:
        die('the strlcpy_x86_of_gen example is missing')
    sec = sec[:m.start()] + '\n' + sec[m.end():]
    if 'strlcpy_x86_of_gen' in sec:
        die('strlcpy_x86_of_gen survives')
    # drop the term-independent source facts (reused from X86WitSt through `open Brownfield.S2BX`)
    for k in KEEP:
        mm = re.search(r'\ntheorem %s : [^\n]*\n' % re.escape(k), sec)
        if not mm:
            die('the declaration %r is missing' % k)
        sec = sec[:mm.start()] + '\n' + sec[mm.end():]
    decls = re.findall(r'^(?:theorem|def) (\S+)', sec, re.M)
    dmap = {}
    for d in decls:
        new = re.sub(r'St(?=(_|$))', 'Stj', d)
        if new == d:
            die('declaration %r is not renamed' % d)
        if new.startswith('strlcpy_x86_'):
            new = 'strlcpy_x86j_' + new[len('strlcpy_x86_'):]
        dmap[d] = new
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
    print('declarations renamed: %d (kept by import: %s)' % (len(dmap), ', '.join(KEEP)))
    for d in sorted(dmap):
        print('  %s -> %s' % (d, dmap[d]))
    if j.count(MUT[0]) != 1:
        die('the red needle occurs %d times' % j.count(MUT[0]))
    red = '-- MUTANT (row 746, LJ-3 red): X86WitSvj with bytesStj_lt\'s bound 2 ^ 40 -> 2 ^ 16\n' + j.replace(MUT[0], MUT[1])
    rl = red.split('\n')
    k = next(i for i, l in enumerate(rl) if l.startswith('theorem bytesStj_lt '))
    print('red site (attempts/X86WitSvjMutB.lean): :%d:%d' % (k + 2, rl[k + 1].find('decide')))
    for p, t in ((OUT_J, j), (OUT_R, red)):
        dest = os.path.join(dry, p) if dry else p
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, 'w' if dry else 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines)' % (dest, t.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
