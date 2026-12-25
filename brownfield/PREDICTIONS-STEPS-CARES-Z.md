# PREDICTIONS-STEPS-CARES-Z: how soon c-ares's hardened count returns, in z (row 1024, route step 3)

Written 2026-12-20 by the 310th vir head, after StepsCheckZK reached items 1 to 3 (e856092e) and before any line of the generator
or of the instance. Every number below is read from `probes/steps2/cares_zk_claims.out` (cares_zk_claims.py on logs/bf-1280.log,
re-run byte-equal, sha256/16 ad21f2fef4773abc). That script imports cares_z_walk.py (row 1024's first act, 73e2cb95: the walk,
the design, the derived loop, tail and z lows, the least rz with a fixpoint, the least a). None is worked out by hand.

## The claims (cares_zk_claims.out)
- 11 labels. x is word 5 (MAIN passes 0, as row 1020), rx 0, and every x. The index is word 2 (label 0: none, D-ZERO). name's
  base is 3 and its length 4. There is no dst: pdb = pdl = 9, past the six words (item 3's form).
- ZP everywhere (zx 2^64) on the loop [1..6] and at label 0; never (zx -1, rz 0) on the tail [7..10].
- rz 2,011. z lows: 2 at labels 2, 3, 5 and 6; 3 at label 4; 0 elsewhere.
- a = 1,628 · 1,533 · 1,155 · 742 · 0 · 293 · 0 · 1,772 · 1,258 · 684 · 291 (labels 0 to 10).

## Predictions
- **NZ1 (the checker).** NSZK.labelsZ accepts the 11 claims as written (no a raised), by the kernel, at the first build that
  checks them. StepsCheckZK.lean is not edited (no diff from e856092e).
- **NZ2 (the start).** `NSZK.startZ` on the main code with 2 words (name's base 0, length 1, dst positions 2 and 3, past them)
  gives `some (38, 0, 0)`, row 1020's start.
- **NZ3 (the bound).** `cares_count_x86j_steps_z` holds on exactly the premises of `cares_count_x86j_steps` (row 1020; the
  generator copies the binders, and premises_same.py's new pair compares the two). Within **3,680 + 2,011 · z** steps of the x86
  model, the machine holds the value the count returns (z the index of name's first zero byte, as an Int, 0 <= z < Ln). The ZP
  that the start needs (Z = z + 1, dst length 0) comes from the premises (hz0, hzL, hzero) by a zero-word lemma in the shape of
  SvZeroStart.lean's, without its disjointness part.
- **NZ4 (axioms).** propext, Classical.choice and Quot.sound, and nothing else, for the top theorem.
- **NZ5 (controls, the model's lists, label by label in Lean).** CZ1, rz 2,011 -> 2,010 at labels [0..6]: refuses [6]. CZ2,
  Z-TEST off (ParZ.ztest false): refuses [1, 3]. CZ3, Z-KNOWN off: refuses [1]. CZ4, label 4's z low 3 -> 2: refuses [4].
  CZ5, label 0's a one less: refuses [0]. CZ6, label 3's z low 2 -> 1: refuses [3].
- **NZ6 (the comparison).** 3,680 + 2,011 z <= 2,286 + 2,011 Ln for every z < Ln: the bound in z is never above row 1020's,
  and is 617 below it at z = Ln - 1. The premises are the same; this is a closed arithmetic corollary, stated beside NZ3.
- **NZ7 (builds).** At most 8 builds from the first after this pin to the top theorem, controls and the start lemma included.

## Not in this pin
Nothing about runs on machine code. The 76 exact word-level runs of cares_z_walk.out (0 over the bound) cannot fail by one step
(least slack 1,394; that page's warning).

## What would show it wrong
A label refused by labelsZ, a control red at other labels than named, a premise added to NZ3, an axiom beyond the three, a
start other than (38, 0, 0).

## Addendum 1 (2026-12-20, the 311th head, before any build after the pin): NZ1 and NZ2 cannot both hold
- **The finding, by reading.** `NSZK.startZ` (StepsCheckZK.lean:367-381 at e856092e) accepts the first call only if
  `(avZ ws e.pdb).isDbase = true ∧ (avZ ws e.pdl).isDlen = true`, where `ws` are the CALL's words. c-ares's call has 6 words
  (`ws.length = P.n` is the conjunct before it) and label 0's pdb = pdl = 9, so `avZ ws 9 = .top`, `isDbase` is false, and
  startZ returns `none`. NZ2's start cannot hold on StepsCheckZK as it stands, so NZ1's "StepsCheckZK.lean is not edited" and
  NZ2 cannot both hold. PRICE-STEPS-Z-K addendum 4 said "the start needs nothing new" from `mainZ` (which marks no dst word
  past main's words); it did not read startZ's test of the call's words. Item 3's control (ZKItem3.lean) checks `chkZ` on
  fragments and never reaches startZ.
- **SZ1 (red first, probes/steps2/ZKStart.lean on e856092e's checker).** `kz_lead`: the main code reaches the call at a price
  of 38 with 6 words, green. `kz_start`, NZ2's statement on label 0's claim alone: red, EXIT=1, exactly 1 error, at kz_start.
- **SZ2 (the rule, probes/steps2/mk_zk3.py, counted, in place).** startZ's dst conjunct becomes "both dst positions past the
  call's words, or dbase and dlen there" (1 replacement, and its docstring); in cheap_mainZ's proof, the obtain (1) and the two
  dst premises of entryZ_holds (2), vacuous when the position is past the words. No other declaration changes: chkZ, labelsZ,
  refusedZ and their proofs are untouched, so ZKItem2 and ZKItem3 are not re-run. StepsCheckZK green at its first build, its 4
  NSZK axiom lines within the three.
- **SZ3.** ZKStart green whole on the new checker (kz_start = some (38, 0, 0)); ZKBaseline (strlcpy's results on NSZK, bf-1315's
  file) green unchanged, sv_startZK included.
- **Effect on the pin.** NZ1's second sentence is refuted (StepsCheckZK.lean is edited); its first is unchanged. NZ2 is then
  measured on the new checker. These builds count against NZ7's 8: SZ1, SZ2 (with ZKStart), SZ3 (ZKBaseline) are 3, and the
  instance is built as one module with its imports (KjZeroStart, X86KjStepsZ, X86KjStepsZCtl).

## Addendum (2026-12-21, the 314th head, row 1042; before the Lean below is built): closed calls where the name is shorter than its buffer, for all three counts
The closed calls of the three bounds in z (this page's, and PREDICTIONS-STEPS-CARES-PA-Z.md's two) have z + 1 = Ln: they do not show the case that a bound in z is for.
`Brownfield/S2B/ClosedKStepsZ2.lean`, by hand, on X86WitSf's machine as it is: name is its 16 zero cells (z = 0, Ln = 16), its other region the frame, and a call with one capability reads the
first two of its four argument words.
- **NZ8.** No premise is left, and both bounds stand in the statements: hardened **3,680** against **34,462**; agent A1's text, hardened, **3,680** against **33,845**; not hardened **3,338**
  against **31,555**.
- **NZ9.** The three standard axioms at most; green within 3 builds.
