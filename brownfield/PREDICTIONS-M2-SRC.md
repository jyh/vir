# PREDICTIONS — STATUS-vir row 600, stage 3: m2's SrcInRange (the fourth premise of S2B's compile_refines_noovf)

Pinned 2026-12-02 by the 136th vir head on local branch `brownfield-layer` at 7630a34, BEFORE SrcMv, SrcTypedMv and the red exist
and before any build. Stages 0a, 0b, 1 and 2 are scored green (RESULTS-M2-CV0, -CV, -TYPED, -STATICS). The template is D6's stage 3
(PREDICTIONS-SUDO-D6-SRC, green at its first build, bf-278): one block per declaration, jump states read from T's term, no new rule.

## What the block map shows (read before this pin)
`python3 -I tools/block_map.py object-SUDO/unescape_one_m2.O0.ll --layer --no-default --movechk --cap-var`, summary line:
`SUMMARY blocks=11 loads=15 stores=10 m=23 not_conditions=2`. The dispatcher has 9 tested blocks (0–8, `mv_chain`) and a default
(tag 9, `mvRet`); the map prints that default as two parts ("block 9" and "default (block 10)"), the two arms of its movechk guard
`t + 1 = 0`, so its "11" is 10 Lean blocks.
- **State:** (tag, sz, sa, t, o, CAP_user_args, CAP_from, 0). t is to's offset into user_args; o is from.addr's offset into from.
- **Conditions (counted by script from the map):** 2 negated tests (`not[tobool_eq]` at block 1, `not[cmp4_eq]` at block 3); 4 data
  tests that are bound variables (blocks 2, 4, 5, 6: constants after substitution); the movechk guards `o + 1 = 0` (blocks 7, 8),
  `t + 1 = 0` (block 8's two arms, the default) and `t + 1 − 1 = 0` (the default's two arms).
- **t moves only with o.** Block 8 is the only increment of t, and it jumps to block 1 at (t + 1, o + 1) on all 4 of its paths.
  Block 7 is o + 1 alone. Block 0 starts both at 0. So **0 ≤ t ≤ o** everywhere, and o is bounded by from's loads.
- **ONE loop, ONE measure.** Every pass loads from[o] at block 1 (so o < Lf), and returns to block 1 only through block 8, at o′ + 1
  where o′ ∈ {o, o + 1} and from[o′] was loaded. So (Lf − o).toNat decreases, block 1's negated test is split, never decided, and
  no zero byte (`hzc`) is needed: from's REGION bounds the loop, not its contents.

## The object (written after this pin)
- **`Brownfield/S2B/SrcMv.lean`** (namespace `Brownfield.SRCM`): `SRMv R ua fr n sz sa t o`, `goR`, `goRR` (the default, tag 9) and
  `jR` over `FatMv`; ONE declaration per block: y9R (the default), y8R, y7R, y6R, y5R, y4R, y3R, y2R, y1B, y0R; the loop `y1R` by
  strong induction on (Lf − o).toNat, assembling the block lemmas in term mode; and **`unesc_m2_cv_srcInRange`**.
- **`Brownfield/S2B/SrcTypedMv.lean`**: `mv_srcInRange_typed`, one application of `ST.srcInRange_transfer` with TransferMv's
  `mv_frag_eMv'`, `mv_frag_typed` and `mv_lowerT_link`.
- **The red, `attempts/SrcMvMutM.lean`**, written by `tools/mk_m2_src_red.py` from SrcMv: y1R's measure `(Lf - o).toNat` replaced
  by `o.toNat` (one line; a measure that grows on every pass).

## The claim
`unesc_m2_cv_srcInRange (ua fr size : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
SrcInRange (MV.eMv' ua size fr, σ)`.

## Predictions
| id | prediction |
|---|---|
| MR1 | **The claim is GREEN with exactly the two hypotheses above**: no user_args region, no Lu, no zero byte (`hzc`), no size bound, no cell value. D6's set exactly. A store or probe at user_args[t] past its region faults, and a fault ends the run. |
| MR2 | **No new rule.** SrcRN's `vrunRSN` walks every block: the 2 negated tests split by `inR_not_const`, the 4 data tests split as constants, and every movechk guard DECIDED from `0 ≤ o` / `0 ≤ t` in context; the default's `t + 1 − 1 = 0` is decided per case after `by_cases t = 0`, as `w9` does. |
| MR3 | **One block per declaration:** 10 block lemmas walk one block each; the loop `y1R` walks nothing. ONE loop and ONE measure (D6 had two loops on one measure). |
| MR4 | `mv_srcInRange_typed` is one application of `ST.srcInRange_transfer` with the three link lemmas. No ⟶₂ lemma about m2 is added. |
| MR5 | Both theorems are on `[propext, Classical.choice, Quot.sound]` at most. |
| MR6 | **Budget:** SrcMv ≤ 200 lines (D6's SrcUv: 269 for 19 blocks and 2 loops), SrcTypedMv ≤ 25. Green within **≤ 3 saltbuild runs** at P2 on committed sources (D6: 1). No `set_option` in either file; a walk over the default heartbeats is CUT, never given a raised limit. Before any fix of a red, its site is READ. |
| MR7 | **0 edits to existing files:** `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files. The stage only adds files. |
| MR8 | **The red** (the measure `o.toNat`): `saltbuild EXIT=1` with exactly **ONE error, at `y1R`**: the decrease obligation (`m′ < m`, the first `by omega` inside `H8`) fails. 0 errors elsewhere, counted in both orders. |

## What would show this file wrong
- a block that needs a cell VALUE, a user_args fact or `hzc` to stay in range;
- t ≤ o failing at a hand-off (a t increment with no o increment that I misread from the map);
- a negated test that has to be DECIDED for the measure, or a guard the stepper splits instead of deciding;
- a hypothesis beyond MR1's; any axiom beyond the three; a raised limit;
- MR8's red at a second declaration, or green;
- this file edited after SrcMv exists, except a dated addendum.
