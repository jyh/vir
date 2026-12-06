#!/usr/bin/env python3
"""mk_cares_count_a1.py — STATUS-vir row 762 stage 2 (PREDICTIONS-CARES-A1-COUNT): `cares_count_a1_value`, the AGENT-WRITTEN fix
A1's count (object-CARES/cares_count_a1.c) over T's `--layer --no-default --movechk` term TL_cares_count_a1_mc, returns
`CRA1.cntA1` (1 + lc s + [0 < z]). GENERATED from GreenCaresCountV.lean (row 709 S6b), never retyped:

usage: python3 -I tools/mk_cares_count_a1.py [--dry-run OUT]   (run from brownfield/; writes Brownfield/GreenCaresCountA1V.lean, 'x')

  * the dispatcher infrastructure, the loop lemma `k1` (blocks 1-6, whose terms are A1's own blocks 1-6) and the entry are the
    plain file's text under identifier renames (each printed, each required to occur): the term `tl_cares_count_mc` -> `…_a1_mc`;
    DlK FatK FatK_subst ck_chain dRetK ck_default TK goK goRK jK k1 eCount eCount_eq -> …A1 names; the chain's 10 tested blocks
    -> 9 and the default's tag 10 -> 9 (A1's term: `land.lhs.true8` is gone, so `if.then7` is 8 and `if.end9` the default 9);
  * term-free names (`sK`, `PostK`, `lc`, `lc_cons_ne`, `lc_esc`) are NOT copied: opened from Brownfield.CK;
  * the tail is derived from the plain `k10`, `k9`, `k7` by listed replacements: kA9 = k10 at tag 9; kA8 = k9 at tag 8 jumping to
    kA9; kA7 = k7 with its zero arm to tag 9 and its byte test at i8 (A1's for.end is `icmp ne i8 %11, 0`, no sign extension:
    `not_dec_true hc` / `dec_false hc` where the plain took `sext8_ne`/`sext8_eq` of them); the plain `k8` (the last byte's '.'
    test) has no counterpart;
  * the claim and its closed control at `\\.` are the plain claim's text with cntK -> cntA1 and the tail's two arms rewritten.
Checks (refuse, rc 1): every replacement's count; no plain term name (`tl_cares_count_mc`, a bare `FatK`, `TK`, `k10`) survives.
LIMITS: text, not elaboration; whether the output builds is the build's question."""
import re
import sys

SRC = 'Brownfield/GreenCaresCountV.lean'
OUT = 'Brownfield/GreenCaresCountA1V.lean'
IDC = "A-Za-z0-9_'.Ͱ-Ͽ₀-₟"
RENAME = [('tl_cares_count_mc_body', 'tl_cares_count_a1_mc_body'), ('tl_cares_count_mc', 'tl_cares_count_a1_mc'),('FatK_subst', 'FatKA_subst'), ('DlK', 'DlKA'), ('FatK', 'FatKA'),
          ('ck_chain', 'cka_chain'), ('dRetK', 'dRetKA'), ('ck_default', 'cka_default'), ('TK', 'TKA'), ('goK', 'goKA'),
          ('goRK', 'goRKA'), ('jK', 'jKA'), ('k1', 'kA1'), ('eCount_eq', 'eCountA1_eq'), ('eCount', 'eCountA1')]


def die(msg):
    raise SystemExit('mk_cares_count_a1: REFUSED, ' + msg)


def ren(s, pairs=RENAME):
    for x, y in pairs:
        n = len(re.findall(r"(?<![%s])%s(?![%s])" % (IDC, re.escape(x), IDC), s))
        s = re.sub(r"(?<![%s])%s(?![%s])" % (IDC, re.escape(x), IDC), lambda _: y, s)
        print('   rename %s -> %s: %d' % (x, y, n))
    return s


def rep(s, pairs, what):
    for old, new, n in pairs:
        if s.count(old) != n:
            die('%s: %r occurs %d times, expected %d' % (what, old[:70], s.count(old), n))
        s = s.replace(old, new)
    print('   %s: %d replacements' % (what, len(pairs)))
    return s


def between(text, a, b):
    i, j = text.index(a), text.index(b)
    return text[i:j]


def main(argv):
    dry = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    t = open(SRC, encoding='utf-8').read()
    infra = between(t, 'def DlK : Tm₂', '/-- T\'s state: the tag, len')
    infra2 = between(t, '/-- The triple from block k\'s entry. -/', '/-! ## The spec -/')
    loop = between(t, '/-- The COUNT loop at block 1', '\nend\n')
    entry = between(t, '/-- The lifted program: T\'s term for `cares_count(name)`. -/', '/-- SK1: p1\'s count\'s VALUE')
    k10 = between(t, '/-- Block 10 (the default)', '/-- Block 9: `len++`')
    k9 = between(t, '/-- Block 9: `len++`', '/-- Block 8 at p = z ≥ 1')
    k7 = between(t, '/-- Block 7 at p = z', '/-- The COUNT loop at block 1')
    infra = rep(infra, [('a `chain` of 10 tested blocks', 'a `chain` of 9 tested blocks', 1),
                        ('.1.length = 10 := rfl', '.1.length = 9 := rfl', 1),
                        ('/-- Block 10, `return len`, is', '/-- Block 9 (A1\'s `if.end9`), `return len`, is', 1)], 'infra')
    infra2 = rep(infra2, [('(.const (.int 10)))', '(.const (.int 9)))', 1), ('enter_default 10 ', 'enter_default 9 ', 1)], 'infra2')
    kA9 = rep(k10, [('/-- Block 10 (the default)', '/-- Block 9 (the default)', 1), ('theorem k10 ', 'theorem kA9 ', 1),
                    ('TK name Ln fn ln 10 ln p', 'TK name Ln fn ln 9 ln p', 1)], 'kA9')
    kA8 = rep(k9, [('/-- Block 9: `len++`', '/-- Block 8 (A1\'s `if.then7`): `len++`', 1), ('then block 10', 'then block 9', 1),
                   ('theorem k9 ', 'theorem kA8 ', 1), ('(BitVec.ofNat 32 (c + 1)) 9 (BitVec.ofNat 32 c)', '(BitVec.ofNat 32 (c + 1)) 8 (BitVec.ofNat 32 c)', 1),
                   ('goK 9 ', 'goK 8 ', 1), ('jK (k10 name', 'jK (kA9 name', 1)], 'kA8')
    kA7 = rep(k7, [('nonzero → block 8 (so z ≥ 1), zero → block 10', 'nonzero → block 8 (len++), zero → block 9 (A1: an i8 compare)', 1),
                   ('theorem k7 ', 'theorem kA7 ', 1),
                   ('(H10 : z = 0 → TK name Ln fn R 10 (BitVec.ofNat 32 C) z)', '(H9 : z = 0 → TK name Ln fn R 9 (BitVec.ofNat 32 C) z)', 1),
                   ('sext8_ne (not_dec_true hc)', 'not_dec_true hc', 1), ('sext8_eq (dec_false hc)', 'dec_false hc', 1),
                   ('jK (H10 hz)', 'jK (H9 hz)', 1)], 'kA7')
    claim = between(t, '/-- SK1: p1\'s count\'s VALUE', '/-! ## SK6')
    head, tail = claim.split("  refine k7 name Ln fn _ z _ hz0 hzL hzero hnz (fun hz1 => ?_) (fun hz => ?_)\n")
    head = rep(head, [('/-- SK1: p1\'s count\'s VALUE at L2 over T\'s `--movechk` term. From name\'s FIRST zero at z (NoZ) and the domain cntK < 2^31,\n  the run returns the i32 word cntK, name unchanged. -/',
                       '/-- Row 762 stage 2: A1\'s count\'s VALUE at L2 over T\'s `--movechk` term. From name\'s FIRST zero at z (NoZ) and the\n  domain cntA1 < 2^31, the run returns the i32 word cntA1 (1 + lc s + [0 < z]), name unchanged. -/', 1),
                      ('theorem cares_count_value ', 'theorem cares_count_a1_value ', 1),
                      ('cntK name fn z', 'cntA1 name fn z', 3), ('unfold cntK at hK\'', 'unfold cntA1 at hK\'', 1)], 'claim head')
    newtail = ("  refine kA7 name Ln fn _ z _ hz0 hzL hzero hnz (fun hz1 => ?_) (fun hz => ?_)\n"
               "  · -- the name is non-empty: one more (block 8), whatever its last byte\n"
               "    have he : cntA1 name fn z = 1 + lc (bsR name fn z 0) + 1 := by\n"
               "      unfold cntA1; simp [show 0 < z by omega]\n"
               "    rw [he]\n"
               "    exact kA8 name Ln fn _ z (by simp [show 0 < z by omega] at hK'; omega)\n"
               "  · -- the name is empty: no more (block 9)\n"
               "    have he : cntA1 name fn z = 1 + lc (bsR name fn z 0) := by\n"
               "      unfold cntA1; simp [hz]\n"
               "    rw [he]; exact kA9 name Ln fn _ z\n\n")
    control = ('/-! ## The closed control at the census witness `\\.` (a BUG name for the 1.11.0 count) -/\n\n'
               'open Brownfield.SR (byteF)\nopen Brownfield.CR (bC zC LqC)\n\n'
               '/-- A1\'s count at `\\.` is 3, the writer\'s 3 bytes, where the 1.11.0 count gives LqC = 2. -/\n'
               'example : cntA1 0 (byteF bC) zC = 3 ∧ cntK 0 (byteF bC) zC = LqC := ⟨by decide, by decide⟩\n\n'
               '/-- The claim instantiates at `\\.` with every hypothesis proved here. -/\n'
               'example := cares_count_a1_value 0 zC bC.length (byteF bC) (by decide) (by decide) (by decide)\n'
               '  (fun j h0 h2 => by\n'
               '    have hj : j = 0 ∨ j = 1 := by have : zC = 2 := rfl; omega\n'
               '    rcases hj with rfl | rfl <;> decide)\n'
               '  (by decide)\n')
    sec = 'section\nvariable (name : Int) (Ln : Nat) (fn : Int → Int)\n\n'
    body = ren(infra + infra2 + sec + kA9 + kA8 + kA7 + loop + '\nend\n\n' + entry + head) + newtail + control
    for bad in ('tl_cares_count_mc', 'k10 ', 'theorem k7', 'theorem k9'):
        if bad in body:
            die('the output keeps %r' % bad)
    if re.search(r"(?<![%s])(FatK|TK|goK|jK)(?![%s])" % (IDC, IDC), body):
        die('a plain dispatcher name survives')
    hdr = ('/-\n  STATUS-vir row 762 stage 2 (PREDICTIONS-CARES-A1-COUNT): the AGENT-WRITTEN fix A1\'s COUNT (object-CARES/cares_count_a1.c,\n'
           '  DESIGN-CARES-AGENT-FIX: `if (*name)` for 1.11.0\'s `if (*name && *(p - 1) != \'.\')`) over T\'s UNMODIFIED --movechk term\n'
           '  (TL_cares_count_a1_mc). From name\'s first zero at z (NoZ) and the domain cntA1 < 2^31 it returns CRA1.cntA1: 1, plus lc,\n'
           '  plus one unless the name is empty. GENERATED by tools/mk_cares_count_a1.py from GreenCaresCountV.lean (renames, the tail\n'
           '  by listed replacements); no source file is edited.\n-/\n'
           'import Brownfield.GreenCaresCountV\nimport Brownfield.GreenCaresRelA1\nimport Brownfield.TL_cares_count_a1_mc\n\n'
           'namespace Brownfield.CKA1\nopen VIRC VIRL1 VIRL2\nopen Brownfield.SL (NoZ sext8_ne sext8_eq not_dec_true)\n'
           'open Brownfield.SU (bsR bsR_succ bsR_end byt rd_bs dec_false)\nopen Brownfield.CS (bv32 rd_dot)\nopen Brownfield.CP (add1_32)\n'
           'open Brownfield.CK (sK PostK lc lc_cons_ne lc_esc cntK)\nopen Brownfield.CRA1 (cntA1)\n\n')
    foot = '\nend Brownfield.CKA1\n\n#print axioms Brownfield.CKA1.kA1\n#print axioms Brownfield.CKA1.cares_count_a1_value\n'
    out = hdr + body + foot
    if dry:
        open(dry, 'w', encoding='utf-8').write(out)
        print('mk_cares_count_a1: DRY %s (%d lines)' % (dry, out.count('\n')))
    else:
        with open(OUT, 'x', encoding='utf-8') as f:
            f.write(out)
        print('mk_cares_count_a1: wrote %s (%d lines)' % (OUT, out.count('\n')))


if __name__ == '__main__':
    main(sys.argv[1:])
