#!/usr/bin/env python3
"""mk_sudo_b1_value.py — STATUS-vir row 766 stages 2 and 3 (PREDICTIONS-SUDO-B1-VALUE): the AGENT-WRITTEN sudo fix B1's VALUE
(`unesc_packed_b1_value`) and its VERSIONS theorem with the shipped fix p2 (`unesc_versions_b1`), over T's unmodified `--movechk` term
TL_unesc_packed_b1_mc. GENERATED from GreenUnescD6P1V.lean (row 704, p1's value on its domain), never retyped:

usage: python3 -I tools/mk_sudo_b1_value.py [--dry-run OUT]   (run from brownfield/; writes Brownfield/GreenUnescD6B1V.lean, 'x')

  * B1 is p1 with ONE added comparison: block 5 (land.lhs.true) tests from[1] against 0, the IR of p2's block 5 byte for byte. So
    every p1 tag n >= 5 is B1's n + 1, the same label (tools/block_map.py on both .ll files; checked below from T's own labels).
    Every tag numeral in the template is renumbered by that map (a `goP n`, a `TVp … n sz`, the default's 12), each counted;
  * identifiers are renamed SIMULTANEOUSLY (one pass, so d10V -> d11V and d9V -> d10V cannot chain), each count printed and
    required > 0;
  * the default block's text and the entry's are SPLICED from T's file by tools/splice_default.py and tools/splice_entry.py, and
    each is asserted EQUAL to p1's (state layout unchanged), so the template's spliced text is kept;
  * p1's DOMAIN is removed: `hitsBug`/`NoBug` and their uses (each removal asserted once); the term-free names `sP` and
    `unesc_len_pos` are opened from Brownfield.SP1, not copied;
  * d3V's backslash arm: p1's domain step ("the argument does not end in this backslash") is replaced by B1's block 5, whose two
    arms are DV1's (GreenUnescD6V1 lines 95-143, p2's own block 5): from[o + 1] = 0 keeps the backslash as the argument's last byte
    (block 10), else o + 1 < z and p1's escape chain runs at blocks 6-9;
  * the claims: the value (p1's, without `hnb`), the versions theorem (p1's `unesc_item5` without `hnb`), the clause p1 FAILS
    (P1ValueNoBugClause, its text with the term renamed) held by B1 beside p1's refutation, and the closed instance at DI4's V2.
Checks (refuse, rc 1): every replacement's count; no p1 name (`FatP`, `TVp`, `goP`, `hitsBug`, `NoBug`, `hnb`) survives.
LIMITS: text, not elaboration; whether the output builds is the build's question."""
import os
import re
import subprocess
import sys

SRC = 'Brownfield/GreenUnescD6P1V.lean'
TL = 'Brownfield/TL_unesc_packed_b1_mc.lean'
TLP = 'Brownfield/TL_unesc_packed_mc.lean'
OUT = 'Brownfield/GreenUnescD6B1V.lean'
IDC = "A-Za-z0-9_'.Ͱ-Ͽ₀-₟"
RENAME = {
    'tl_unesc_packed_mc_body': 'tl_unesc_packed_b1_mc_body',
    'DlP': 'DlB', 'FatP_subst': 'FatB_subst', 'FatP': 'FatB', 'sp_chain': 'sb_chain', 'pRet': 'bRet',
    'sp_default': 'sb_default', 'TVp': 'TVb', 'goP': 'goB', 'goRP': 'goRB', 'jP': 'jB',
    'd12V': 'd13V', 'd10V': 'd11V', 'd9V': 'd10V', 'd8V': 'd9V',
    'H9o': 'H10o', 'H9s': 'H10s', 'H8': 'H9', 'H10': 'H11',
}


def die(msg):
    raise SystemExit('mk_sudo_b1_value: REFUSED, ' + msg)


def tag(n):
    return n + 1 if n >= 5 else n


def ren(s):
    names = sorted(RENAME, key=len, reverse=True)
    pat = re.compile(r"(?<![%s])(%s)(?![%s])" % (IDC, '|'.join(re.escape(x) for x in names), IDC))
    counts = {x: 0 for x in names}

    def sub(m):
        counts[m.group(1)] += 1
        return RENAME[m.group(1)]
    s = pat.sub(sub, s)
    for x in names:
        print('   rename %s -> %s: %d' % (x, RENAME[x], counts[x]))
        if counts[x] == 0:
            die('rename %s matched nothing' % x)
    return s


def retag(s):
    """Every tag numeral: `goP n` (before the rename), `TVp … hU n sz`, `fu) n sz`, `fu) n (BitVec`, and the default's 12."""
    n_go = n_tv = 0

    def go(m):
        nonlocal n_go
        n_go += 1
        return 'goP %d' % tag(int(m.group(1)))

    def tv(m):
        nonlocal n_tv
        n_tv += 1
        return '%s %d %s' % (m.group(1), tag(int(m.group(2))), m.group(3))
    s = re.sub(r'(?<![%s])goP (\d+)(?= rfl)' % IDC, go, s)
    s = re.sub(r'(hU|fu\)) (\d+) (sz |\(BitVec)', tv, s)
    print('   retag goP: %d, TVp positions: %d' % (n_go, n_tv))
    if (n_go, n_tv) != (13, 15):
        die('retag counts %r, expected (13, 15) (P1V lines 109-304, enumerated at the pin)' % ((n_go, n_tv),))
    return s


def rep(s, pairs, what):
    for old, new, n in pairs:
        if s.count(old) != n:
            die('%s: %r occurs %d times, expected %d' % (what, old[:80], s.count(old), n))
        s = s.replace(old, new)
    print('   %s: %d replacements' % (what, len(pairs)))
    return s


def run(args):
    r = subprocess.run([sys.executable, '-I'] + args, capture_output=True, text=True)
    if r.returncode != 0:
        die('%s rc %d: %s' % (args[0], r.returncode, r.stderr.strip()))
    return r.stdout.rstrip('\n')


def labels(tlll):
    out = run(['tools/block_map.py', tlll, '--layer', '--no-default', '--movechk'])
    line = out.splitlines()[0]
    if not line.startswith('labels: '):
        die('block_map printed no labels line for %s' % tlll)
    return eval(line[len('labels: '):], {})   # block_map's own repr of a list of (int, str)


HEADER = '''/-
  STATUS-vir row 766, stages 2 and 3 (PREDICTIONS-SUDO-B1-VALUE): the AGENT-WRITTEN fix B1 for sudo CVE-2021-3156 (D6), as
  theorems. B1 is sudo 1.9.5p1's loop over k packed arguments with upstream's escape test `from[1] != '\\0'` ALONE (one line, no
  room checks; DESIGN-SUDO-AGENT-FIX), over T's UNMODIFIED `--movechk` term TL_unesc_packed_b1_mc. GENERATED by
  tools/mk_sudo_b1_value.py from GreenUnescD6P1V.lean (p1's value on its domain), never retyped:
  - B1's block 5 (land.lhs.true) is the one added comparison, p2's block 5 IR byte for byte; every p1 tag n >= 5 is B1's n + 1;
  - p1's DOMAIN (no argument ends in a backslash, `NoBug`) is GONE: block 5 decides it. At from[o + 1] = 0 the backslash is the
    argument's last byte and B1 keeps it (DV1's arm, p2's); else o + 1 < z and p1's escape chain runs at blocks 6-9;
  - the one hypothesis beyond p2's (DV2's) is the caller's sizing, |S| <= D: B1 has no room check, so t < D comes from the
    invariant as in p1.
  On it, B1 and the shipped fix p2 have ONE value triple (`unesc_versions_b1`); the clause p1 FAILS without its domain, B1 meets
  (`b1_removes_domain`). No library file is edited.
-/
import Brownfield.GreenUnescD6P1V
import Brownfield.TL_unesc_packed_b1_mc
'''

BS5 = '''        -- B1's ADDED TEST (block 5): from[o + 1] against 0
        refine goB 5 rfl rfl rfl ?_; vrunV FatB_subst
        refine ite_cases rfl rfl (fun hc3 => ?_) (fun hc3 => ?bsEnd)
        case bsEnd =>
          -- from[o + 1] is zero: o + 1 = z, the backslash is the argument's last byte, and B1 keeps it (block 10)
          have hz1 : BitVec.ofInt 8 (ff (fr + (o + 1))) = 0 := sext8_eq (dec_false hc3)
          have hL1 : o + 1 = z := by
            rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
            · exact absurd hz1 (hnz (o + 1) (by omega) h)
            · exact h
          refine jB (H10o ?_) rfl rfl
          rw [hr, hL1, bsR_end] at hall
          rw [hL1, bsR_end]
          exact hall
        -- from[o + 1] is not zero, so o + 1 < z: p1's escape chain, at blocks 6-9
        have hb1 : BitVec.ofInt 8 (ff (fr + (o + 1))) ≠ 0 := sext8_ne (not_dec_true hc3)
        have hlt1 : o + 1 < z := by
          rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
          · exact h
          · exfalso; rw [h] at hb1; exact hb1 hzz
'''

CLAIMS = '''/-! ## The claims -/

/-- The lifted program: T's term for `unescape_packed(user_args, size, from, k)` with the AGENT-WRITTEN fix B1 (sudo 1.9.5p1's loop
  with upstream's escape test alone). -/
def eUnescPackedB1 (ua size fr k : Int) : Tm₂ := raiseT (tl_unesc_packed_b1_mc ua size fr k)

/-- The entry with the dispatcher's fix atom FOLDED as `FatB` (spliced by tools/splice_entry.py, never typed). -/
theorem eUnescPackedB1_eq (ua size fr k : Int) : eUnescPackedB1 ua size fr k =
    @ENTRY@ := rfl

/-- THE VALUE of B1, over k ≠ 0 arguments packed in one from region, over T's unmodified `--movechk` term: p1's hypotheses
  WITHOUT its domain clause. S fits size (|S| ≤ D, the caller's sizing; sudo's set_cmnd meets it). Then the result is user_args
  itself, from is unchanged, and user_args holds S with its last byte overwritten by NUL, then fu. -/
theorem unesc_packed_b1_value (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPackedB1 ua size fr k)
      (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) := by
  rw [eUnescPackedB1_eq]
  vrunV FatB_subst
  exact jB (d0V size k hsz zs hk hne hseg hSD _ _ _ _) rfl rfl

/-- THE VERSIONS THEOREM (row 766 stage 3). On every input whose S fits size, the bug's inputs included, the agent-written B1 and
  the fix sudo's maintainers shipped in 1.9.5p2 (p2) satisfy the SAME value triple from the same precondition: no run of either
  faults, and every run of either that finishes returns user_args, leaves from unchanged, and leaves user_args holding the same
  bytes. -/
theorem unesc_versions_b1 (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPackedB1 ua size fr k)
        (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) ∧
      Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k)
        (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) := by
  refine ⟨unesc_packed_b1_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg hSD, ?_⟩
  have h := unesc_packed_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg
  simp only [vOfP, hOfP, if_pos hSD] at h
  exact h

@CLAUSE@

/-- THE FIX AS ONE STATEMENT: p1's value statement without its domain clause is FALSE for p1 (SP1.p1_value_needs_domain, by
  DI4's V2) and TRUE for B1. -/
theorem b1_removes_domain : B1ValueClause ∧ ¬ Brownfield.SP1.P1ValueNoBugClause :=
  ⟨unesc_packed_b1_value, Brownfield.SP1.p1_value_needs_domain⟩

/- The closed instance at DI4's V2 (`\\` NUL `x` NUL `AAAA` NUL, k = 2, size 4), the bug input where p1 sticks: every hypothesis
  holds by `decide` (the arguments of SP1.p1_value_needs_domain), so B1 and p2 share one value triple THERE. -/
example := unesc_versions_b1 Brownfield.SRD.bV2.length 0 Brownfield.SRD.LuV2 Brownfield.SRD.kV2 Brownfield.SRD.LuV2
  Brownfield.SRD.bV2.length (fun _ => 0) (Brownfield.SR.byteF Brownfield.SRD.bV2) Brownfield.SRD.zsV2 (by decide)
  (by decide) (by decide) Brownfield.SRD.segV2 (by decide)

end Brownfield.SB1

#print axioms Brownfield.SB1.d3V
#print axioms Brownfield.SB1.d1V
#print axioms Brownfield.SB1.unesc_packed_b1_value
#print axioms Brownfield.SB1.unesc_versions_b1
#print axioms Brownfield.SB1.b1_removes_domain
'''


def main(argv):
    dry = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    # the tag map, from T's own labels (never typed)
    lp = labels('object-SUDO/unescape_packed.O0.ll')
    lb = labels('object-SUDO/unescape_packed_b1.O0.ll')
    if len(lp) != 13 or len(lb) != 14 or lb[5][1] != 'land.lhs.true':
        die('labels: p1 %d, B1 %d, B1 block 5 %r' % (len(lp), len(lb), lb[5] if len(lb) > 5 else None))
    for n, lab in lp:
        if n >= 5 and lab.rstrip('0123456789') != lb[tag(n)][1].rstrip('0123456789'):
            die('label map: p1 %d %s vs B1 %d %s' % (n, lab, tag(n), lb[tag(n)][1]))
    print('   tag map from T labels: p1 n >= 5 -> B1 n + 1, %d labels checked (numeric suffixes aside)' % sum(1 for n, _ in lp if n >= 5))
    # the spliced texts: B1's default and entry EQUAL p1's
    dp = run(['tools/splice_default.py', TLP, 'tl_unesc_packed_mc_body', '11'])
    db = run(['tools/splice_default.py', TL, 'tl_unesc_packed_b1_mc_body', '12'])
    if dp != db:
        die('B1 default text differs from p1 default text')
    ep = run(['tools/splice_entry.py', TLP, 'tl_unesc_packed_mc', 'FatP', 'user_args=ua', 'size=size', 'from=fr', 'k=k'])
    eb = run(['tools/splice_entry.py', TL, 'tl_unesc_packed_b1_mc', 'FatB', 'user_args=ua', 'size=size', 'from=fr', 'k=k'])
    if ep.replace('FatP', 'FatB') != eb:
        die('B1 entry text differs from p1 entry text (FatP -> FatB)')
    print('   splice: default EQUAL (%d B), entry EQUAL under FatP -> FatB (%d B)' % (len(db), len(eb)))

    t = open(SRC, encoding='utf-8').read()
    if ('def pRet : Code := ' + dp + '\n') not in t:
        die('the template pRet is not the splice of p1 default')
    if ('    ' + ep + ' := rfl\n') not in t:
        die('the template entry is not the splice of p1 entry')

    i0 = t.index("/-! ## p1's dispatcher -/")
    iC = t.index('/-! ## The claims -/')
    body = t[i0:iC]
    clause = t[t.index('/-- IL1\'s statement WITHOUT the domain\'s first clause'):t.index('/-- IL5: that statement is FALSE.')]

    # 1. remove the domain and p1-only definitions (before any rename, on p1's text)
    dom0 = body.index('/-! ## The domain')
    dom1 = body.index('section\nvariable')
    print('   removed the domain section: %d lines (hitsBug, its 3 lemmas, NoBug, unesc_len_pos)' % body[dom0:dom1].count('\n'))
    body = body[:dom0] + body[dom1:]
    sp0 = body.index("/-- p1's state: the tag")
    sp1 = body.index("/-- The value triple from block n's entry over p1's term")
    body = body[:sp0] + body[sp1:]

    # 2. the hnb removals and d3V's backslash arm (on p1's names)
    body = rep(body, [
        ("/-- T's dispatcher for unescape_packed (p1) is a `chain` of 12 tested blocks", "/-- T's dispatcher for unescape_packed (B1) is a `chain` of 13 tested blocks", 1),
        ('example : (splitN 64 tl_unesc_packed_mc_body).1.length = 12 := rfl', 'example : (splitN 64 tl_unesc_packed_mc_body).1.length = 13 := rfl', 1),
        ("/-- Block 12, for.end, is the chain's default (spliced by tools/splice_default.py at LASTTAG 11, never typed)",
         "/-- Block 13, for.end, is the chain's default (spliced by tools/splice_default.py at LASTTAG 12, never typed; = p1's)", 1),
        ('(.const (.int 12)))\n    (h : Triple P (((raiseT pRet)', '(.const (.int 13)))\n    (h : Triple P (((raiseT pRet)', 1),
        ('exact enter_default 12 sp_chain', 'exact enter_default 13 sp_chain', 1),
        ("/-- The value triple from block n's entry over p1's term", "/-- The value triple from block n's entry over B1's term", 1),
        ('/-- Block 12 (for.end, the default)', '/-- Block 13 (for.end, the default)', 1),
        ('/-- Blocks 10 and 11 (while.end, for.inc)', '/-- Blocks 11 and 12 (while.end, for.inc)', 1),
        ('/-- Block 9 (if.end), the join', '/-- Block 10 (if.end), the join', 1),
        ('/-- Block 8 (if.then): `from++` past the backslash (its probe reads from[o]), then block 9 at o + 1.',
         '/-- Block 9 (if.then): `from++` past the backslash (its probe reads from[o]), then block 10 at o + 1.', 1),
        ('''/-- IL2: the inner loop at block 3, by strong induction on z − o. The invariant: `P ++ (unesc (bsR fr ff z o) ++ R) = S` (DV1's),
  |S| ≤ D, and the rest of the argument does not hit the bug. At a backslash the bug clause gives o + 1 < z, so the escape never
  reaches the NUL; no data test of p1's is needed for it. -/''',
         '''/-- The inner loop at block 3, by strong induction on z − o. The invariant: `P ++ (unesc (bsR fr ff z o) ++ R) = S` (DV1's) and
  |S| ≤ D. At a backslash B1's block 5 tests from[o + 1]: at 0 the backslash is kept (DV1's arm), else o + 1 < z and the escape
  never reaches the NUL. No domain. -/''', 1),
        ('      hitsBug (bsR fr ff z o) = false → P ++ (unesc (bsR fr ff z o) ++ R) = S →',
         '      P ++ (unesc (bsR fr ff z o) ++ R) = S →', 1),
        ('intro t o P hm hso hoz ht0 hP hnb hall', 'intro t o P hm hso hoz ht0 hP hall', 1),
        ('      -- every arrival at block 9 that copies the byte at o\n', '      -- every arrival at block 10 that copies the byte at o\n', 1),
        (' = S → hitsBug (bsR fr ff z (o + 1)) = false →\n', ' = S →\n', 1),
        (':= fun h hb\' =>', ':= fun h =>', 1),
        ('(by simp; omega) hb\' (by rw [List.append_assoc', '(by simp; omega) (by rw [List.append_assoc', 1),
        ('''        -- THE DOMAIN AT WORK: the argument does not end in this backslash, so o + 1 < z
        have hlt1 : o + 1 < z := by
          rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
          · exact h
          · exfalso
            rw [hr, h, bsR_end, h92] at hnb
            exact absurd hnb (by decide)
''', '@BS5@', 1),
        ('''        have hnb' := hnb
        rw [hr, h92, hr1] at hnb'
''', '', 1),
        ('        -- the escape: block 8, then block 9 copying c at o + 1\n', '        -- the escape: block 9, then block 10 copying c at o + 1\n', 1),
        (" (by rw [hitsBug_esc hs] at hnb'; exact hnb')", '', 1),
        ('        -- a space after the backslash: block 9 copying the backslash at o\n',
         '        -- a space after the backslash: block 10 copying the backslash at o\n', 1),
        ("\n            (by rw [hr1]; rw [hitsBug_sp hs] at hnb'; exact hnb')", '', 1),
        ('''        refine jP (H9o ?_ ?_) rfl rfl
        · rw [hr, unesc_keep hne, List.cons_append] at hall; exact hall
        · rw [hr, hitsBug_keep hne] at hnb; exact hnb
''', '''        refine jP (H9o ?_) rfl rfl
        rw [hr, unesc_keep hne, List.cons_append] at hall; exact hall
''', 1),
        ('    · -- from[o] is zero: o = z, the argument is written, block 10\n',
         '    · -- from[o] is zero: o = z, the argument is written, block 11\n', 1),
        ('''/-- IL3: the OUTER loop at block 1, by induction on j, k.addr's value. The invariant: P ++ joinS o zs = S, |zs| = j, Seg o zs,
  NoBug o zs, 0 ≤ o,''', '''/-- The OUTER loop at block 1, by induction on j, k.addr's value. The invariant: P ++ joinS o zs = S, |zs| = j, Seg o zs,
  0 ≤ o,''', 1),
        ('      Seg fr Lf ff o zs → NoBug fr ff o zs → 0 ≤ o →', '      Seg fr Lf ff o zs → 0 ≤ o →', 1),
        ('intro ka t o P zs hj hz _ _ _ hP _ h1 hall', 'intro ka t o P zs hj hz _ _ hP _ h1 hall', 1),
        ('intro ka t o P zs hj hz hseg hnb ho hP ht0 _ hall', 'intro ka t o P zs hj hz hseg ho hP ht0 _ hall', 1),
        ('      obtain ⟨hb, hnb\'⟩ := hnb\n', '', 1),
        ("hz' hrest hnb'\n", "hz' hrest\n", 1),
        (' _ t o P rfl (Int.le_refl o) hoz ht0 hP hb hall)', ' _ t o P rfl (Int.le_refl o) hoz ht0 hP hall)', 1),
        (' (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)\n', ' (hseg : Seg fr Lf ff 0 zs)\n', 1),
        (' zs rfl hk.symm hseg hnb (Int.le_refl 0)', ' zs rfl hk.symm hseg (Int.le_refl 0)', 1),
    ], 'domain + backslash arm')

    # 3. tags, then names (simultaneous), then the new arm (already in B1's names)
    body = retag(body)
    body = ren(body)
    body = body.replace('@BS5@', BS5)
    clause = rep(clause, [
        ("/-- IL1's statement WITHOUT the domain's first clause (no argument hits the bug). -/",
         "/-- p1's value statement WITHOUT its domain clause (SP1.P1ValueNoBugClause, the same text), over B1's term. -/", 1),
        ('def P1ValueNoBugClause : Prop :=', 'def B1ValueClause : Prop :=', 1),
        ('(eUnescPackedP1 ua size fr k)', '(eUnescPackedB1 ua size fr k)', 1),
    ], 'clause')

    head = t[t.index('namespace Brownfield.SP1'):i0]
    head = rep(head, [
        ('namespace Brownfield.SP1', 'namespace Brownfield.SB1', 1),
        ('open Brownfield.SL (sext8_ne not_dec_true)', 'open Brownfield.SL (sext8_ne sext8_eq not_dec_true)', 1),
        ('open Brownfield.SD (NoZr Seg joinS vOfP hOfP put_last eUnescPacked unesc_packed_value)\n',
         'open Brownfield.SD (NoZr Seg joinS vOfP hOfP put_last eUnescPacked unesc_packed_value)\n'
         'open Brownfield.SP1 (sP unesc_len_pos)\n', 1),
    ], 'head')
    out = HEADER + '\n' + head + body.replace("/-! ## p1's dispatcher -/", "/-! ## B1's dispatcher -/", 1) \
        + CLAIMS.replace('@ENTRY@', eb).replace('@CLAUSE@', clause.rstrip('\n'))

    # `NoBug fr`: the predicate's use (P1ValueNoBugClause is named on purpose, in b1_removes_domain)
    for bad in ('FatP', 'TVp', 'goP', 'goRP', 'jP ', 'hitsBug', 'NoBug fr', 'hnb', 'tl_unesc_packed_mc', 'd12V', '@'):
        if bad in out:
            die('a p1 name or placeholder survives: %r' % bad)
    path = dry or OUT
    with open(path, 'x', encoding='utf-8') as f:
        f.write(out)
    print('mk_sudo_b1_value: wrote %s (%d lines, %d B)' % (path, out.count('\n'), len(out.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
