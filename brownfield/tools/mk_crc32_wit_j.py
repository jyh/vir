#!/usr/bin/env python3
"""mk_crc32_wit_j.py — STATUS-vir row 750 (PREDICTIONS-HARDENED-CJ-3): from row 744's plain witness Brownfield/S2B/X86WitCr.lean,
GENERATE
  * Brownfield/S2B/X86WitCrj.lean: the HARDENED twin — X86WitCr's sections from `/-! ### the code facts` to `end Brownfield.S2BX`,
    in namespace Brownfield.S2BXJ with `open Brownfield.S2BX` (card template-twin-namespace); X86WitCr's term-independent part
    (the table store, the joint store's facts `hcrcCr` … `hbCr`, the layout `layCr` and the machine `cpuCr`, `driverCall_cr`,
    before the copied sections) reused by import, `hbyteZ` (the byte premise at "a") from X86WitZj; the `crc32_x86_of_gen`
    `example` DROPPED (G's re-derivation has no hardened twin); token renames: the term (`eTy`/`Γc` → `eTyj`/`Γcj`), the x86
    theorem (`crc32_x86` → `crc32_x86j`) and EVERY declaration of the copy (a `j` after its `Cr` tag; `crc32_x86_` →
    `crc32_x86j_`); the exact byte count replaced by the probe's reading (BYTES, a required argument); `hbyteZ` inserted after
    `fgCr` at the 2 applications; the tail lines that name a renamed declaration requalified;
  * attempts/X86WitCrjMutB.lean: the red, X86WitCrj with ONE change, `bytesCrj_lt`'s bound 2 ^ 40 → 2 ^ 16 (rows 744–748's red);
and print the red's predicted site (line:column of the `decide` after `rw [bytesCrj_eq];`, codepoints, located by search).
Template: tools/mk_adler_wit_j.py (row 748).
usage: python3 -I tools/mk_crc32_wit_j.py BYTES [--dry DIR]   (run from brownfield/)
Refusals (rc 2): a section marker missing; an edit anchor not at its stated count; a copied declaration not renamed; a plain term
or theorem token surviving; BYTES not a decimal. Renames are token-bounded (no identifier character or ' on either side).
LIMITS: text renames, not elaboration; whether the outputs build is the build's question, not this tool's."""
import os
import re
import sys

SRC = 'Brownfield/S2B/X86WitCr.lean'
OUT_J = 'Brownfield/S2B/X86WitCrj.lean'
OUT_R = 'attempts/X86WitCrjMutB.lean'
PLAIN_BYTES = '241175'
TERMS = [('eTy', 'eTyj'), ('Γc', 'Γcj'), ('crc32_x86', 'crc32_x86j')]
HB = [('2 fnZ fgCr hcrcCr', '2 fnZ fgCr hbyteZ hcrcCr', 2)]
GEN_EX = ('example := crc32_x86_of_gen 0 2 gTCr p0Z 2 fnZ fgCr hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru\n'
          '  clCru hgCr hbCr (ilen := ilen15) (base := base0) (C := CCr) (p := PCr) (L := layCr) rfl rfl\n'
          '  (fun _ => (by decide : 1 ≤ 15)) hbytesCr needMainCr needTblCr layCr_ok hcanonCr retcCr stubCr (s := cpuCr) driverCall_cr rfl\n'
          '  hliveCr aCr (run₂ NCr cCr).2 wCr stepsCr evCr\n\n')
PRE = [(GEN_EX, '', 1),
       ('/-! ### the two theorems at every closed argument (harness/headline_apps.py reads a library `example`) -/',
        '/-! ### the theorem at the closed argument (harness/headline_apps.py reads a library `example`) -/', 1)]
MUT = ('(lower2T Γcj (eTyj 0 2) []).1) < 2 ^ 40 := by\n  rw [bytesCrj_eq]; decide',
       '(lower2T Γcj (eTyj 0 2) []).1) < 2 ^ 16 := by\n  rw [bytesCrj_eq]; decide')
HEADER = '''/-
  [row 750, PREDICTIONS-HARDENED-CJ-3: GENERATED from X86WitCr.lean's code-fact, run, example and main-side sections by
  tools/mk_crc32_wit_j.py]
  A CLOSED application of the HARDENED crc32_z (row 750: `crc32_x86j`, its plain twin plus the byte premise `hbyte`) at row
  744's input: crc = 0, buf "a" at p0Z (len = Lb = 2) and zlib's CRC table at gTCr, on X86WitCr's machine. Reused by import:
  X86WitCr's table store, joint store, source facts (`hcrcCr` … `hbCr`), layout and machine, and X86WitZj's `hbyteZ` (the two
  cells 97 and 0). Re-derived here for the hardened term `eTyj 0 2`: the code facts (an exact count, @BYTES@ bytes by the probe
  bf-647, then the bound), the source run (NCr's 1000 steps), the `example`, the closed application, the walk (fuel 2000) and the
  main side. X86WitCr's second `example` (`crc32_x86_of_gen`, G's re-derivation) has no hardened twin and is not copied. The red
  is attempts/X86WitCrjMutB.lean (`bytesCrj_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitCr
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Cvj

namespace Brownfield.S2BXJ
'''


def die(msg):
    print('mk_crc32_wit_j: REFUSED: ' + msg, file=sys.stderr)
    sys.exit(2)


def tok_re(t):
    return re.compile(r"(?<![\w'])" + re.escape(t) + r"(?![\w'])")


def edit(text, old, new, count):
    n = text.count(old)
    if n != count:
        die('anchor %r occurs %d times (expected %d)' % (old[:60], n, count))
    return text.replace(old, new)


def gen(nbytes):
    src = open(SRC, encoding='utf-8').read()
    lines = src.split('\n')
    try:
        i0 = next(i for i, l in enumerate(lines) if l.startswith('/-! ### the code facts'))
        i1 = next(i for i, l in enumerate(lines) if l == 'end Brownfield.S2BX')
        opens = [l for l in lines[:i0] if l.startswith('open ')]
    except StopIteration:
        die('a section marker is missing in ' + SRC)
    sec = '\n'.join(lines[i0:i1])
    for old, new, n in PRE:
        sec = edit(sec, old, new, n)
    decls = re.findall(r'^(?:theorem|def) (\S+)', sec, re.M)
    dmap = {}
    for d in decls:
        new = re.sub(r'Cr(?=(_|$))', 'Crj', d)
        if new == d:
            die('declaration %r is not renamed' % d)
        if new.startswith('crc32_x86_'):
            new = 'crc32_x86j_' + new[len('crc32_x86_'):]
        dmap[d] = new
    for d, nw in sorted(dmap.items(), key=lambda kv: -len(kv[0])):
        sec = tok_re(d).sub(nw, sec)
    for old, nw in TERMS:
        sec = tok_re(old).sub(nw, sec)
    for old, new, n in [('= %s :=' % PLAIN_BYTES, '= %s :=' % nbytes, 1)] + HB:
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
    head = HEADER.replace('@BYTES@', '{:,}'.format(int(nbytes)))
    out = head + '\n'.join(opens) + '\nopen Brownfield.S2BX\n\n' + sec + '\nend Brownfield.S2BXJ\n\n' + '\n'.join(tail) + '\n'
    return out, dmap


def main(argv):
    if not argv or not re.fullmatch(r'\d+', argv[0]):
        die('BYTES (the probe\'s exact count) is required')
    nbytes = argv[0]
    dry = argv[argv.index('--dry') + 1] if '--dry' in argv else None
    j, dmap = gen(nbytes)
    print('declarations renamed: %d (the term-independent part is before the copied sections: reused by import)' % len(dmap))
    for d in sorted(dmap):
        print('  %s -> %s' % (d, dmap[d]))
    if j.count(MUT[0]) != 1:
        die('the red needle occurs %d times' % j.count(MUT[0]))
    red = '-- MUTANT (row 750, CJ-3 red): X86WitCrj with bytesCrj_lt\'s bound 2 ^ 40 -> 2 ^ 16\n' + j.replace(MUT[0], MUT[1])
    rl = red.split('\n')
    k = next(i for i, l in enumerate(rl) if l.startswith('theorem bytesCrj_lt '))
    m = next(i for i in range(k, len(rl)) if rl[i] == '  rw [bytesCrj_eq]; decide')
    print('red site (attempts/X86WitCrjMutB.lean): :%d:%d' % (m + 1, rl[m].find('decide')))
    for p, t in ((OUT_J, j), (OUT_R, red)):
        dest = os.path.join(dry, p) if dry else p
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, 'w' if dry else 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines)' % (dest, t.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
