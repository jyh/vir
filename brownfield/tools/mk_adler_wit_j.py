#!/usr/bin/env python3
"""mk_adler_wit_j.py — STATUS-vir row 748 (PREDICTIONS-HARDENED-AJ-3): from row 589's plain witness Brownfield/S2B/X86WitAd.lean,
GENERATE
  * Brownfield/S2B/X86WitAdj.lean: the HARDENED twin — X86WitAd's sections from `/-! ### the code facts` to `end Brownfield.S2BX`,
    in namespace Brownfield.S2BXJ with `open Brownfield.S2BX` (card template-twin-namespace); X86WitAd's term-independent source
    facts (`haRAd` … `hb0Ad`, before the copied sections) and the machine (X86WitZv's) reused by import, `hbyteZ` (the byte
    premise at "a") from X86WitZj; token renames: the term (`eTyA`/`Γa` → `eTyAj`/`Γaj`), the x86 theorem (`adler_x86` →
    `adler_x86j`) and EVERY declaration of the copy (a `j` after its `Ad` tag; `adler_x86_` → `adler_x86j_`); the exact byte
    count replaced by the probe's reading (BYTES, a required argument); `hbyteZ` inserted after `fnZ` at the 2 applications; the
    tail lines that name a renamed declaration requalified;
  * attempts/X86WitAdjMutB.lean: the red, X86WitAdj with ONE change, `bytesAdj_lt`'s bound 2 ^ 40 → 2 ^ 16 (rows 744–746's red);
and print the red's predicted site (line:column of the `decide` after `rw [bytesAdj_eq];`, codepoints).
Template: tools/mk_strlcpy_wit_j.py (row 746).
usage: python3 -I tools/mk_adler_wit_j.py BYTES [--dry DIR]   (run from brownfield/)
Refusals (rc 2): a section marker missing; an edit anchor not at its stated count; a copied declaration not renamed; a plain term
or theorem token surviving; BYTES not a decimal. Renames are token-bounded (no identifier character or ' on either side).
LIMITS: text renames, not elaboration; whether the outputs build is the build's question, not this tool's."""
import os
import re
import sys

SRC = 'Brownfield/S2B/X86WitAd.lean'
OUT_J = 'Brownfield/S2B/X86WitAdj.lean'
OUT_R = 'attempts/X86WitAdjMutB.lean'
PLAIN_BYTES = '849711'
TERMS = [('eTyA', 'eTyAj'), ('Γa', 'Γaj'), ('adler_x86', 'adler_x86j')]
HB = [('2 2 fnZ haRAd', '2 2 fnZ hbyteZ haRAd', 2)]
MUT = ('(lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1) < 2 ^ 40 := by\n  rw [bytesAdj_eq]; decide',
       '(lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1) < 2 ^ 16 := by\n  rw [bytesAdj_eq]; decide')
HEADER = '''/-
  [row 748, PREDICTIONS-HARDENED-AJ-3: GENERATED from X86WitAd.lean's code-fact, run, example and main-side sections by
  tools/mk_adler_wit_j.py]
  A CLOSED application of the HARDENED adler32_z (row 748: `adler_x86j`, its plain twin plus the byte premise `hbyte`) at row
  589's input: adler = 1, buf "a" at p0Z (len = L = 2), on X86WitAd's machine. Reused by import: X86WitAd's source facts (`haRAd`
  … `hb0Ad`) and X86WitZv's machine, and X86WitZj's `hbyteZ` (the two cells 97 and 0). Re-derived here for the hardened term
  `eTyAj 1 2`: the code facts (an exact count, @BYTES@ bytes by the probe bf-632, then the bound), the source run (NAd's 1000 steps), the
  `example`, the closed application, the walk (fuel 2000) and the main side. The red is attempts/X86WitAdjMutB.lean
  (`bytesAdj_lt`'s bound 2 ^ 16).
-/
import Brownfield.S2B.X86WitAd
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86Avj

namespace Brownfield.S2BXJ
'''


def die(msg):
    print('mk_adler_wit_j: REFUSED: ' + msg, file=sys.stderr)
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
    decls = re.findall(r'^(?:theorem|def) (\S+)', sec, re.M)
    dmap = {}
    for d in decls:
        new = re.sub(r'Ad(?=(_|$))', 'Adj', d)
        if new == d:
            die('declaration %r is not renamed' % d)
        if new.startswith('adler_x86_'):
            new = 'adler_x86j_' + new[len('adler_x86_'):]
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
    print('declarations renamed: %d (the source facts haRAd … hb0Ad are before the copied sections: reused by import)' % len(dmap))
    for d in sorted(dmap):
        print('  %s -> %s' % (d, dmap[d]))
    if j.count(MUT[0]) != 1:
        die('the red needle occurs %d times' % j.count(MUT[0]))
    red = '-- MUTANT (row 748, AJ-3 red): X86WitAdj with bytesAdj_lt\'s bound 2 ^ 40 -> 2 ^ 16\n' + j.replace(MUT[0], MUT[1])
    rl = red.split('\n')
    k = next(i for i, l in enumerate(rl) if l.startswith('theorem bytesAdj_lt '))
    print('red site (attempts/X86WitAdjMutB.lean): :%d:%d' % (k + 3, rl[k + 2].find('decide')))
    for p, t in ((OUT_J, j), (OUT_R, red)):
        dest = os.path.join(dry, p) if dry else p
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, 'w' if dry else 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines)' % (dest, t.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
