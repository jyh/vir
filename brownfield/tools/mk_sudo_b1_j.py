#!/usr/bin/env python3
"""mk_sudo_b1_j.py — STATUS-vir row 768 (PREDICTIONS-SUDO-B1-J): the AGENT-WRITTEN sudo fix B1 over its HARDENED term, at L2:
`unesc_packed_b1_cvj_value`, `unesc_versions_b1_j` (B1 and p2 hardened, one post) and `b1_removes_domain_j`, over T's
`--poison-join --movechk-formed --cap-var` term TL_unesc_packed_b1_mcvj closed by its two caps. GENERATED, never retyped:

usage: python3 -I tools/mk_sudo_b1_j.py [--dry-run OUT]   (run from brownfield/; writes Brownfield/GreenUnescD6B1J.lean, 'x')

  * THE VALUE is GreenUnescD6P1CvJV.lean (p1's hardened value, row 745) under tools/mk_sudo_b1_value.py's B1 delta (row 766),
    restated on the hardened text: p1's domain removed (every `hnb`/`NoBug` use, each asserted once), every p1 tag n >= 5
    renumbered to n + 1 (13 `goUpj n`, 15 TVupj positions, the default's 12, counts asserted; the map checked from T's labels),
    identifiers renamed in ONE simultaneous pass (each count printed and > 0), and d3V's domain step replaced by B1's block 5 (the
    plain generator's arm with the hardened names and `vrunVJ`); block 5 reads from[o + 1], whose byte fact `hbo1` the template
    already has in context before block 4. The default block (tools/default_block_cv.py) and the closed entry
    (tools/splice_entry_cv.py) are asserted EQUAL to p1's hardened ones, so the template's texts are kept.
  * THE VERSIONS THEOREM is Item5J.lean's `unesc_item5_j` (row 756) without `hnb`, p1's hardened term and value replaced by
    B1's; its closed instance is Item5J's (the hardened x86 witness's arguments) without the no-bug argument.
  * THE CLAUSE is NeedsDomainJ.lean's `P1ValueNoBugClauseJ` text over B1's term; `b1_removes_domain_j` pairs it with
    `p1_value_needs_domain_j`; the closed V2 instance takes that refutation's own arguments, `hbyte` included.
Checks (refuse, rc 1): every replacement's count; no p1 hardened name (`FatUpj`, `TVupj`, `goUpj`, `jUpj`, `eUpj'`, `hitsBug`,
`NoBug fr`, `hnb`, `d12V`) survives.
LIMITS: text, not elaboration; whether the output builds is the build's question."""
import re
import subprocess
import sys

SRC = 'Brownfield/GreenUnescD6P1CvJV.lean'
I5J = 'Brownfield/Item5J.lean'
NDJ = 'Brownfield/NeedsDomainJ.lean'
TL = 'Brownfield/TL_unesc_packed_b1_mcvj.lean'
TLP = 'Brownfield/TL_unesc_packed_mcvj.lean'
OUT = 'Brownfield/GreenUnescD6B1J.lean'
IDC = "A-Za-z0-9_'.Ͱ-Ͽ₀-₟"
RENAME = {
    'tl_unesc_packed_mcvj_body': 'tl_unesc_packed_b1_mcvj_body', 'DlUpj': 'DlBj', 'FatUpj_subst': 'FatBj_subst',
    'FatUpj': 'FatBj', 'upj_chain': 'bj_chain', 'upjRet': 'bjRet', 'upj_default': 'bj_default', 'TVupj': 'TVbj',
    'goUpj': 'goBj', 'goRUpj': 'goRBj', 'jUpj': 'jBj', 'd12V': 'd13V', 'd10V': 'd11V', 'd9V': 'd10V', 'd8V': 'd9V',
    'H9o': 'H10o', 'H9s': 'H10s', 'H8': 'H9', 'H10': 'H11', "eUpj'_eq": "eBj'_eq", "eUpj'": "eBj'", 'eUpj': 'eBj',
}


def die(msg):
    raise SystemExit('mk_sudo_b1_j: REFUSED, ' + msg)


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
    n_go = n_tv = 0

    def go(m):
        nonlocal n_go
        n_go += 1
        return 'goUpj %d' % tag(int(m.group(1)))

    def tv(m):
        nonlocal n_tv
        n_tv += 1
        return '%s %d %s' % (m.group(1), tag(int(m.group(2))), m.group(3))
    s = re.sub(r'(?<![%s])goUpj (\d+)(?= rfl)' % IDC, go, s)
    s = re.sub(r'(hU|fu\)) (\d+) (sz |\(BitVec)', tv, s)
    print('   retag goUpj: %d, TVupj positions: %d' % (n_go, n_tv))
    if (n_go, n_tv) != (13, 15):
        die('retag counts %r, expected (13, 15)' % ((n_go, n_tv),))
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


def labels(ll):
    line = run(['tools/block_map.py', ll, '--layer', '--no-default', '--movechk']).splitlines()[0]
    if not line.startswith('labels: '):
        die('block_map printed no labels line for %s' % ll)
    return eval(line[len('labels: '):], {})


HEADER = '''/-
  STATUS-vir row 768 (PREDICTIONS-SUDO-B1-J): the AGENT-WRITTEN sudo fix B1 (upstream's escape test `from[1] != '\\0'` alone;
  DESIGN-SUDO-AGENT-FIX) over its HARDENED term, at L2: T's `--poison-join --movechk --movechk-formed --cap-var` term
  TL_unesc_packed_b1_mcvj, closed by its two caps. Each claim is its plain twin (GreenUnescD6B1V, row 766) plus `hbyte` (every
  cell of from's region a byte), last. GENERATED by tools/mk_sudo_b1_j.py: the value is GreenUnescD6P1CvJV.lean (p1's hardened
  value) under row 766's B1 delta (the domain removed, tags n >= 5 -> n + 1, B1's block 5 from p2's arm); the versions theorem is
  Item5J's hardened p1 version theorem without its no-bug hypothesis, over B1's term; the clause is NeedsDomainJ's
  `P1ValueNoBugClauseJ` over B1's term. No source file is edited.
-/
import Brownfield.NeedsDomainJ
import Brownfield.Item5J
import Brownfield.TL_unesc_packed_b1_mcvj

'''

BS5 = '''        -- B1's ADDED TEST (block 5): from[o + 1] against 0 (its read's byte fact is `hbo1`, in context)
        refine goBj 5 rfl rfl rfl ?_; vrunVJ FatBj_subst
        refine ite_cases rfl rfl (fun hc3 => ?_) (fun hc3 => ?bsEnd)
        case bsEnd =>
          -- from[o + 1] is zero: o + 1 = z, the backslash is the argument's last byte, and B1 keeps it (block 10)
          have hz1 : BitVec.ofInt 8 (ff (fr + (o + 1))) = 0 := sext8_eq (dec_false hc3)
          have hL1 : o + 1 = z := by
            rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
            · exact absurd hz1 (hnz (o + 1) (by omega) h)
            · exact h
          refine jBj (H10o ?_) rfl rfl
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

SEC = '''section
open Brownfield.UJ (eUj' unesc_packed_cvj_value)
open Brownfield.S2BX (fnZ gSc hbyteZ kUn neUn p0Z pbSc sdUn segUn szUn)

'''

B1RD = '''/-- THE FIX AS ONE STATEMENT, HARDENED: p1's hardened value statement without its no-bug clause is FALSE for p1
  (NDJ.p1_value_needs_domain_j, by V2) and TRUE for B1. -/
theorem b1_removes_domain_j : B1ValueClauseJ ∧ ¬ Brownfield.NDJ.P1ValueNoBugClauseJ :=
  ⟨unesc_packed_b1_cvj_value, Brownfield.NDJ.p1_value_needs_domain_j⟩

/-- The closed instance at DI4's V2, the bug input where p1 sticks: every hypothesis, `hbyte` included, by the arguments of
  NDJ.p1_value_needs_domain_j, so B1 and p2 share one hardened value triple THERE. -/
example := unesc_versions_b1_j @V2ARGS@

end

end Brownfield.SB1J

#print axioms Brownfield.SB1J.eBj'_eq
#print axioms Brownfield.SB1J.d3V
#print axioms Brownfield.SB1J.d1V
#print axioms Brownfield.SB1J.unesc_packed_b1_cvj_value
#print axioms Brownfield.SB1J.unesc_versions_b1_j
#print axioms Brownfield.SB1J.b1_removes_domain_j
'''


def main(argv):
    dry = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    lp, lb = labels('object-SUDO/unescape_packed.O0.ll'), labels('object-SUDO/unescape_packed_b1.O0.ll')
    if len(lp) != 13 or len(lb) != 14 or lb[5][1] != 'land.lhs.true':
        die('labels: p1 %d, B1 %d' % (len(lp), len(lb)))
    for n, lab in lp:
        if n >= 5 and lab.rstrip('0123456789') != lb[tag(n)][1].rstrip('0123456789'):
            die('label map: p1 %d %s vs B1 %d %s' % (n, lab, tag(n), lb[tag(n)][1]))
    print('   tag map from T labels: p1 n >= 5 -> B1 n + 1 (8 labels checked)')
    dp = run(['tools/default_block_cv.py', TLP, 'tl_unesc_packed_mcvj_body'])
    db = run(['tools/default_block_cv.py', TL, 'tl_unesc_packed_b1_mcvj_body'])
    if dp != db:
        die('B1 hardened default differs from p1 hardened default')
    caps = ['user_args=ua', 'size=size', 'from=fr', 'k=k', '--', 'from=fr', 'user_args=ua']
    ep = run(['tools/splice_entry_cv.py', TLP, 'tl_unesc_packed_mcvj', 'FatUpj'] + caps)
    eb = run(['tools/splice_entry_cv.py', TL, 'tl_unesc_packed_b1_mcvj', 'FatBj'] + caps)
    if ep.replace('FatUpj', 'FatBj') != eb:
        die('B1 hardened entry differs from p1 hardened entry (FatUpj -> FatBj)')
    print('   splice: default EQUAL (%d B), closed entry EQUAL under FatUpj -> FatBj (%d B)' % (len(db), len(eb)))

    t = open(SRC, encoding='utf-8').read()
    if ('def upjRet : Code := ' + dp + '\n') not in t or ('    ' + ep + ' := rfl\n') not in t:
        die('the template default or entry is not the splice of p1 hardened term')
    head = t[t.index('namespace Brownfield.UPJ'):t.index("/-! ## p1's dispatcher -/")]
    body = t[t.index("/-! ## p1's dispatcher -/"):t.index('/-! ## The claims -/')]
    entry = t[t.index("/-- The CLOSED instance of p1's cap-var term"):t.index('/-- Row 745 (HP3)')]
    claim = t[t.index('/-- Row 745 (HP3)'):t.index('end Brownfield.UPJ')]

    head = rep(head, [('namespace Brownfield.UPJ', 'namespace Brownfield.SB1J', 1),
                      ('open Brownfield.SL (sext8_ne not_dec_true)', 'open Brownfield.SL (sext8_ne sext8_eq not_dec_true)', 1),
                      ('open Brownfield.SP1 (NoBug hitsBug hitsBug_esc hitsBug_keep hitsBug_sp sP unesc_len_pos)',
                       'open Brownfield.SP1 (sP unesc_len_pos)', 1)], 'head')
    body = rep(body, [
        ("/-! ## p1's dispatcher -/", "/-! ## B1's dispatcher -/", 1),
        ("/-- T's dispatcher for unescape_packed (p1) is a `chain` of 12 tested blocks", "/-- T's dispatcher for unescape_packed (B1) is a `chain` of 13 tested blocks", 1),
        ('example : (splitN 64 tl_unesc_packed_mcvj_body).1.length = 12 := rfl', 'example : (splitN 64 tl_unesc_packed_mcvj_body).1.length = 13 := rfl', 1),
        ("/-- The DEFAULT block of p1's cap-var dispatcher (the right-hand side is tools/default_block_cv.py's output, spliced\n  by tools/mk_unesc_p1_cv.py, never typed). -/",
         "/-- The DEFAULT block of B1's cap-var dispatcher, block 13 (the right-hand side is tools/default_block_cv.py's output, = p1's,\n  spliced by tools/mk_sudo_b1_j.py, never typed). -/", 1),
        ('(.const (.int 12)))\n    (h : Triple P (((raiseT upjRet)', '(.const (.int 13)))\n    (h : Triple P (((raiseT upjRet)', 1),
        ('exact enter_default 12 upj_chain', 'exact enter_default 13 upj_chain', 1),
        ("/-- The value triple from block n's entry over p1's term", "/-- The value triple from block n's entry over B1's term", 1),
        ('/-- Block 12 (for.end, the default)', '/-- Block 13 (for.end, the default)', 1),
        ('/-- Blocks 10 and 11 (while.end, for.inc)', '/-- Blocks 11 and 12 (while.end, for.inc)', 1),
        ('/-- Block 9 (if.end), the join', '/-- Block 10 (if.end), the join', 1),
        ('  -- row 745: block 9 reads from[o] (one read in each arm', "  -- row 745: block 10 (p1's 9) reads from[o] (one read in each arm", 1),
        ('/-- Block 8 (if.then): `from++` past the backslash (its probe reads from[o]), then block 9 at o + 1.',
         '/-- Block 9 (if.then): `from++` past the backslash (its probe reads from[o]), then block 10 at o + 1.', 1),
        ('''/-- IL2: the inner loop at block 3, by strong induction on z − o. The invariant: `P ++ (unesc (bsR fr ff z o) ++ R) = S` (DV1's),
  |S| ≤ D, and the rest of the argument does not hit the bug. At a backslash the bug clause gives o + 1 < z, so the escape never
  reaches the NUL; no data test of p1's is needed for it. -/''',
         '''/-- The inner loop at block 3, by strong induction on z − o. The invariant: `P ++ (unesc (bsR fr ff z o) ++ R) = S` (DV1's) and
  |S| ≤ D. At a backslash B1's block 5 tests from[o + 1]: at 0 the backslash is kept (DV1's arm), else o + 1 < z and the escape
  never reaches the NUL. No domain. -/''', 1),
        ('      hitsBug (bsR fr ff z o) = false → P ++ (unesc (bsR fr ff z o) ++ R) = S →', '      P ++ (unesc (bsR fr ff z o) ++ R) = S →', 1),
        ('intro t o P hm hso hoz ht0 hP hnb hall', 'intro t o P hm hso hoz ht0 hP hall', 1),
        ('blocks 5-7 read from[o + 1] (o < z < Lf)', "blocks 5-8 read from[o + 1] (o < z < Lf; block 5 is B1's added test)", 1),
        ('      -- every arrival at block 9 that copies the byte at o\n', '      -- every arrival at block 10 that copies the byte at o\n', 1),
        (' = S → hitsBug (bsR fr ff z (o + 1)) = false →\n', ' = S →\n', 1),
        (":= fun h hb' =>", ':= fun h =>', 1),
        ("(by simp; omega) hb' (by rw [List.append_assoc", '(by simp; omega) (by rw [List.append_assoc', 1),
        ('''        -- THE DOMAIN AT WORK: the argument does not end in this backslash, so o + 1 < z
        have hlt1 : o + 1 < z := by
          rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
          · exact h
          · exfalso
            rw [hr, h, bsR_end, h92] at hnb
            exact absurd hnb (by decide)
''', '@BS5@', 1),
        ("        have hnb' := hnb\n        rw [hr, h92, hr1] at hnb'\n", '', 1),
        ('        -- the escape: block 8, then block 9 copying c at o + 1\n', '        -- the escape: block 9, then block 10 copying c at o + 1\n', 1),
        (" (by rw [hitsBug_esc hs] at hnb'; exact hnb')", '', 1),
        ('        -- a space after the backslash: block 9 copying the backslash at o\n', '        -- a space after the backslash: block 10 copying the backslash at o\n', 1),
        ("\n            (by rw [hr1]; rw [hitsBug_sp hs] at hnb'; exact hnb')", '', 1),
        ('''        refine jUpj (H9o ?_ ?_) rfl rfl
        · rw [hr, unesc_keep hne, List.cons_append] at hall; exact hall
        · rw [hr, hitsBug_keep hne] at hnb; exact hnb
''', '''        refine jUpj (H9o ?_) rfl rfl
        rw [hr, unesc_keep hne, List.cons_append] at hall; exact hall
''', 1),
        ('    · -- from[o] is zero: o = z, the argument is written, block 10\n', '    · -- from[o] is zero: o = z, the argument is written, block 11\n', 1),
        ('''/-- IL3: the OUTER loop at block 1, by induction on j, k.addr's value. The invariant: P ++ joinS o zs = S, |zs| = j, Seg o zs,
  NoBug o zs, 0 ≤ o,''', '''/-- The OUTER loop at block 1, by induction on j, k.addr's value. The invariant: P ++ joinS o zs = S, |zs| = j, Seg o zs,
  0 ≤ o,''', 1),
        ('      Seg fr Lf ff o zs → NoBug fr ff o zs → 0 ≤ o →', '      Seg fr Lf ff o zs → 0 ≤ o →', 1),
        ('intro ka t o P zs hj hz _ _ _ hP _ h1 hall', 'intro ka t o P zs hj hz _ _ hP _ h1 hall', 1),
        ('intro ka t o P zs hj hz hseg hnb ho hP ht0 _ hall', 'intro ka t o P zs hj hz hseg ho hP ht0 _ hall', 1),
        ("      obtain ⟨hb, hnb'⟩ := hnb\n", '', 1),
        ("hz' hrest hnb'\n", "hz' hrest\n", 1),
        (' _ t o P rfl (Int.le_refl o) hoz ht0 hP hb hall)', ' _ t o P rfl (Int.le_refl o) hoz ht0 hP hall)', 1),
        (' (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)\n', ' (hseg : Seg fr Lf ff 0 zs)\n', 1),
        (' zs rfl hk.symm hseg hnb (Int.le_refl 0)', ' zs rfl hk.symm hseg (Int.le_refl 0)', 1),
    ], 'domain + backslash arm')
    body = retag(body)

    entry = rep(entry, [("/-- The CLOSED instance of p1's cap-var term", "/-- The CLOSED instance of B1's hardened cap-var term", 1),
                        ('spliced by tools/mk_unesc_p1_cv.py, never typed', 'spliced by tools/mk_sudo_b1_j.py, never typed', 1)], 'entry')
    claim = rep(claim, [
        ('''/-- Row 745 (HP3): the HARDENED p1's VALUE at L2 over T's `--poison-join --movechk --movechk-formed` term: IL1's claim plus
  `hbyte`, every cell of from's region a byte. IL1: THE VALUE of p1 on the domain. sudo 1.9.5p1's VULNERABLE unescape loop, over k ≠ 0 arguments packed in one from region,
  over T's unmodified `--movechk` term. Beyond DV2's four hypotheses: no argument hits the bug, and S fits size. Then the result
  is user_args itself, from is unchanged, and user_args holds S with its last byte overwritten by NUL, then fu. -/''',
         '''/-- Row 768: the HARDENED B1's VALUE at L2 over T's `--poison-join --movechk --movechk-formed` term: `unesc_packed_b1_value`'s
  claim plus `hbyte`, every cell of from's region a byte. No domain clause; S fits size. Then the result is user_args itself,
  from is unchanged, and user_args holds S with its last byte overwritten by NUL, then fu. -/''', 1),
        ('theorem unesc_packed_p1_cvj_value ', 'theorem unesc_packed_b1_cvj_value ', 1),
        ('    (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)\n', '    (hseg : Seg fr Lf ff 0 zs)\n', 1),
        (' zs hk hne hseg hnb hSD _ _ _ _', ' zs hk hne hseg hSD _ _ _ _', 1),
    ], 'claim')
    eu = "/-! ## The claims -/\n\n/-- B1's HARDENED `--cap-var` term, OPEN over Γ₀ = [CAP_from, CAP_user_args]. -/\ndef eUpj (size k : Int) : Tm₂ := raiseT (tl_unesc_packed_b1_mcvj size k)\n\n"
    # ONE rename pass over the body and the claims together (the entry names live only in the claims)
    MARK = '\n-- @SPLIT@\n'
    both = ren(body + MARK + eu + entry + claim)
    body, claims = both.split(MARK)
    body = body.replace('@BS5@', BS5)

    i5 = open(I5J, encoding='utf-8').read()
    a = i5.index('/-- Row 756: `unesc_item5` over the HARDENED')
    b = i5.index('\n\nend\n', a)
    vers = rep(i5[a:b] + '\n\n', [
        ('/-- Row 756: `unesc_item5` over the HARDENED instances, `hbyte` last (generated from the plain theorem). -/',
         "/-- Row 768: `unesc_versions_b1` over the HARDENED instances, `hbyte` last: on every input whose S fits size, the bug's\n  included, B1 and p2 share one value triple. -/", 1),
        ('theorem unesc_item5_j ', 'theorem unesc_versions_b1_j ', 1),
        ('    (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)\n', '    (hseg : Seg fr Lf ff 0 zs)\n', 1),
        ("(eUpj' ua size fr k)", "(eBj' ua size fr k)", 1),
        ('unesc_packed_p1_cvj_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg hnb hSD hbyte', 'unesc_packed_b1_cvj_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg hSD hbyte', 1),
        ('/-- The closed instance (every hypothesis proved here). -/', "/-- The closed instance off the bug (Item5J's: the hardened x86 witness's arguments, without its no-bug one). -/", 1),
        ('example := unesc_item5_j ', 'example := unesc_versions_b1_j ', 1),
        (' segUn noBugUn sdUn', ' segUn sdUn', 1),
    ], 'versions')
    nd = open(NDJ, encoding='utf-8').read()
    clause = nd[nd.index("/-- Row 760: row 756's hardened p1 value statement"):nd.index('/-- Row 760: the hardened statement is FALSE')]
    clause = rep(clause, [
        ("/-- Row 760: row 756's hardened p1 value statement (`unesc_packed_p1_cvj_value`) WITHOUT the no-bug clause. -/",
         "/-- NDJ.P1ValueNoBugClauseJ's text (p1's hardened value statement without its no-bug clause), over B1's hardened term. -/", 1),
        ('def P1ValueNoBugClauseJ : Prop :=', 'def B1ValueClauseJ : Prop :=', 1),
        ("(eUpj' ua size fr k)", "(eBj' ua size fr k)", 1)], 'clause')
    k = nd.index('(h Brownfield.SRD.bV2.length 0 ')
    e = nd.index('<;> decide))\n', k) + len('<;> decide)')
    v2 = nd[k + len('(h '):e]
    out = HEADER + head + body + claims + SEC + vers + clause + B1RD.replace('@V2ARGS@', v2)
    for bad in ('FatUpj', 'TVupj', 'goUpj', 'jUpj', "eUpj'", 'eUpj ', 'hitsBug', 'NoBug fr', 'hnb', 'd12V', '@', 'unesc_item5_j',
                'unesc_packed_p1_cvj_value', 'tl_unesc_packed_mcvj'):
        if bad in out:
            die('a p1 hardened name or placeholder survives: %r' % bad)
    path = dry or OUT
    with open(path, 'x', encoding='utf-8') as f:
        f.write(out)
    print('mk_sudo_b1_j: wrote %s (%d lines, %d B)' % (path, out.count('\n'), len(out.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
