# PREDICTIONS-UNESC-W-X86-S3B — STATUS-vir row 827, stage S3b: W's 29 block lemmas and four loops at stage 3 (pinned before the builds)

Written 2026-12-06 by the 201st vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-915, bf-916 and bf-917**, after
the one pre-pin measurement the plan orders (bf-914, the profile of block 22 on a dry attempts copy). The objects are committed
with this file. The stage is PLAN-UNESC-W-X86-S3 §4's S3b (estimate 3–7 logs), after S3b0 (RESULTS-UNESC-W-X86-S3B0).
**Every result names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the
caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## 1. Measured before the pin
- **bf-914 (the profile, PLAN §3's flagged block):** `attempts/S3bProfB22.lean`, the frame and `w22R` as SrcUw.lean states
  them (vrunRSNJGDR), async off: `saltbuild EXIT=1` with exactly 1 error, 43:62 "unexpected token '#count_heartbeats'; expected
  'lemma'" — a SLIP: `#count_heartbeats in` was written AFTER the docstring. The parser dropped
  the docstring and ran `#count_heartbeats in theorem w22R …`: **Used 354,270 heartbeats** (elaboration and kernel), over the
  default 200,000 (the planner's WALKED 305,746; 1.16×), and w22R closed with no other error (its one warning: section
  variable hNA unused). **The fork, posted on the bus with both arms:** (A) a DISCLOSED `set_option maxHeartbeats 400000 in` on
  w22R alone, at the measured need (the 177th head's arm, a seat card), or (B) PLAN §3's cut after the first
  dispatch probe with the tail spliced verbatim. **Taken: (A)** (no splice tool exists for W; the measure is in hand).
- **The derived jump table** (`tools/mk_unesc_w_s3b.py --print`, logs/mk-unesc-w-s3b.out, 29 lines): every block's targets and
  each target's new state, read from T's JUMP tuples (CP1 IDENTICAL to TL_unesc_w_fixed_mcvj.lean). It agrees with block_tree's
  page (logs/block-tree-unesc-w.out) block for block; the slot changes are b0 (size 0, d7 0, av 1, to 0, from 0, retval 0, flag
  false, tag 0), b2 (d7 0), b4 (d7 + 1), b5 (size + (d7 + 1)), b6 and b26 (av + 1), b9, b21, b24 (flag true), b10 (av 1, to 0),
  b11 (from 0, tag := the loaded cell), b19 (from + 1), b22 (to + 1, from + 1), b25 (to + 1), b27 (to − 1, retval 0, flag false).
- **A plan correction, found reading T's term (no Lean):** PLAN §3 names b27 as the one test to split by hand. b1 and b11 also
  hold one: the tag test `not[eq[v, (0,)]]` is an Int prim on a LOADED cell, which RSN's rules neither decide (v is free) nor
  split (`inR_not_const` takes `not[const]` only: a typed `cmp` result, as in b3, b13 and b15, is a constant after its step).
  W's term holds exactly two `.ite (.prim .not [(.prim .eq [(.var 0), (.const (.int 0))` (b1, b11) and three `.ite (.prim .not
  [(.var 0)` (b3, b13, b15), counted in TL_unesc_w_fixed_mcvj.lean at this pin. The generator splits b1's and b11's after the
  run (srcR_iteB, `by hinr`) and b27's before it.

## 2. The objects
- `tools/mk_unesc_w_s3b.py` (new): the generator. DERIVED from T: every jump's target and new state (a slot's value rendered by
  a fixed table; a `letOp`-bound name only by (name, op, args) as block_map renders them; a cap or the trailing constant that
  changes, an unrendered value, or two jumps to one target with different states: REFUSED rc 5). HAND-WRITTEN in it (the design,
  PLAN §3): the regions, the docstrings, b11's tag taken at every value, b3's strlen premise, the three splits, b28 by goRRU.
- `Brownfield/S2B/SrcUw.lean` (GENERATED): the frame `SRU` (sWv's 12 slots; `goRU`, `goRRU`, `jRU`), the regions `SU1` (0 ≤ av
  ≤ La), `SU2` (that, 0 ≤ to ≤ Lc, 0 ≤ from ≤ 2^60), `SU3` (av, to), `SU4` (to), `toNat_lt_of_disp` (the strlen read's bound as
  d7.toNat < 2^60), `w28R` (the default) and `w0R`–`w27R` in CPS, each stepped by S3b0's `vrunRSNJGDR`; lookups for NewArgv,
  call, s1, s2 and La, Lc, L1, L2 ≤ 2^60 are section hypotheses.
- `Brownfield/S2B/SrcUwL.lean` (HAND-WRITTEN): `toNat_inc64u`, the four loops by strong induction — `w3L` (strlen, 2^60 −
  d7.toNat), `w1L` (loop 1, (La − av).toNat), `w13L` (unescape, (Lc − to).toNat), `w11L` (loop 2, (La − av).toNat) — and
  `uw_srcR`: block 0's entry in range at EVERY state.
- `attempts/S3bArm.lean`, **THE ARM** (GENERATED, `--arm --profile`): SrcUw.lean's text with its 29 stepper calls S3a's
  `vrunRSNJGD` (no bound from a dispatch's read), namespace Brownfield.SRCUWA, and a PROFILE: `set_option Elab.async false`
  after the imports and `#count_heartbeats in` before each block lemma's docstring (29). Nothing else differs.
- SrcUw.lean and the arm each carry exactly ONE `set_option` on a declaration: `maxHeartbeats 400000` on w22R (§1's arm A).

## 3. Predictions
| id | prediction |
|---|---|
| S3B-1 | A fresh regeneration into scratch at the score is byte-equal (`cmp` 0) for SrcUw.lean (no flag), attempts/S3bArm.lean (`--arm --profile`) and logs/mk-unesc-w-s3b.out (`--print`). |
| S3B-2 | **THE ARM, red FIRST** (built before SrcUw.lean is ever built): bf-915 `attempts/S3bArm.lean`: `saltbuild EXIT=1`, exactly **3** errors in both orders (`:L:C: error` 3, `^error:` 0), one in each of `w3R`, `w19R`, `w22R` and none elsewhere: **390** and **432** (b19's and b22's jump), each omega failing on the SIXTH premise `s_from + 1 ≤ 1152921504606846976` (its `by` at col 83, its `omega` at col 86; which of the two Lean prints is not pinned), and **154 or 155** (b3: the strlen premise's `by assumption` at 154:60/63 finds no read bound; whether that failure commits the first alternative or falls to the second, 155, is per tactic: a seat card). |
| S3B-2p | The arm's profile prints 29 readings ("Used N heartbeats"). **A rule fixed now, applied by dated ADDENDUM before bf-916:** a block other than b22 reading over 180,000 gets the same disclosed budget (400,000, or its reading × 1.2 rounded up to 100,000 if higher); none over ⇒ no addendum. The arm's readings proxy the green's (the same walk but for `srcR_dispR`'s facts). |
| S3B-3 | bf-916 `Brownfield.S2B.SrcUw`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **30** `#print axioms` lines (`toNat_lt_of_disp`, `w0R`–`w28R`), each a subset of `[propext, Classical.choice, Quot.sound]`. |
| S3B-4 | bf-917 `Brownfield.S2B.SrcUwL`, built only after bf-916 reads EXIT=0: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; **6** axiom lines (`toNat_inc64u`, `w3L`, `w1L`, `w13L`, `w11L`, `uw_srcR`), each within the three. |
| S3B-5 | 4 logs (bf-914 the profile, bf-915, bf-916, bf-917), inside the 3–7 estimate. |
| S3B-5b | bf-916 builds w22R inside its 400,000 budget (no timeout), and no other declaration of SrcUw.lean times out at 200,000. |
| S3B-6 | No existing file is edited by the stage: `git diff --name-only --diff-filter=MDR <this pin>^..HEAD` lists 0 files at the score. |

## What would show the design wrong
- A block red under the new stepper. Its residual says which: omega failing at a jump ⇒ the block's region lacks a fact (the
  premise table is wrong there); a goal left at an `ite`, a load or a store ⇒ a rule the family lacks (as b1/b11 were found).
- b3 red at its strlen premise under the NEW stepper: the read's disjunction is in context in a form `toNat_lt_of_disp` does not
  meet by `assumption` (e.g. toIntS's value not printing as `s_d7.toInt`); then the helper is restated from the printed form.
- A loop red: the measure's step (`toNat_inc64u`'s `x + 1` form against b4's, or omega on `Int.toNat`).
- THE ARM green: the bound came from elsewhere, and S3b0's rule is not what W needs.

## Not in this stage
S3d: from the top (`eWv'_eq`), the typed transfer (`ST.srcInRange_transfer`), and `uw_compile_noovf` with hsrc discharged under
La, Lc, L1, L2 ≤ 2^60.
