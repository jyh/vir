# STATUS-vir row 537, stage 2: strlcpy's scan, NUL store and claim — predictions, pinned BEFORE any stage-2 proof

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`, after stage 1 (RESULTS-STRLCPY-TRIPLE-1, 40d3bf6).
**When this file is committed, no stage-2 proof is in the tree.** The builder is this head, which also built stage 1: these
predictions are written by an author who has seen the stage-1 proof, and are scored as such.

## Stage 2's scope
Discharge stage 1's premise `H8T` (blocks 8–15) and compose the price note's claim `strlcpy_safe`. The file is GreenStrlcpy2.lean,
which imports GreenStrlcpy1. Its blocks:
- 8: the nleft test. nleft ≠ 0 goes to 15; nleft = 0 goes to 9.
- 9: the dsize test. dsize ≠ 0 goes to 10, the NUL store `*dst = '\0'` at o_dst; dsize = 0 goes to 11. Then 11 → 12.
- 12, 13, 14: the scan `while (*src++)`, with src's movechk probe. A nonzero byte goes 13 → 12; a zero byte goes 14 → 15. Both
  arms move src's offset by 1.
- 15 (the default): `ofInt 64 (o_src − 0)`, then `chk subNsw 64 … 1`, then `ret`.

## Predictions
| id | prediction | falsified if | written |
|---|---|---|---|
| SB1 | **Stage 1 is enough as it stands.** `H8T`, with `At8` exactly as stage 1 states it, is proved with **0 lines changed** in GreenStrlcpy1.lean (nor in Stepper, StepperV, Green or TL_strlcpy_mc). | any line of those files changes | after stage 1 |
| SB2 | **The scan** (`y12`) closes by strong induction on `(k − o).toNat`, where k is hnul's witness. The invariant is `0 ≤ o ∧ NoZ s fs o`: dst's offset and contents are universal, and nothing about dst is carried. The test uses `ite_cases`, and each declaration takes one trip. **No new stepper rule.** | a rule is added; the invariant needs another conjunct; a limit is raised | after stage 1 |
| SB3 | **Block 15** needs exactly ONE op fact beyond the stepper: a lemma that `chk subNsw .w64` answers on `[ofInt 64 o, 1]` when 1 ≤ o ≤ Ls < 2^63 (in the style of TLOps' `addNsw32`, written in the stage-2 file). The `ret` reaches PostS by weakening dst's region to `∃ g`. | a second op fact, or a Triple rule, is needed | after stage 1 |
| SB4 | **The claim** `strlcpy_safe` takes exactly the price note's three hypotheses: `0 ≤ dsize ∧ dsize ≤ Ld`, `Ls < 2^63` and hnul (`∃ k : Int, 0 ≤ k ∧ k < Ls ∧ BitVec.ofInt 8 (fs (s + k)) = 0`). Its conclusion is `Triple (RegionAt s Ls fs ∗ RegionAt d Ld fd) (eStrlcpy d s dsize) (PostS s d Ls Ld fs)`, on [propext, Classical.choice, Quot.sound]. | another hypothesis is needed, or another axiom appears | after stage 1 |
| SB5 | **Three reds, each a ONE-LINE mutant, each with ONE error at a named step:** (R1, hLs) `clear hLs` as y15's first tactic: the error is at block 15's chk step, because the fit `o − 1 < 2^63` cannot be derived. (R2, dsize ≤ Ld) `clear` of the Ld bound before y8's block-10 stepping: the error is at the step after `vrunV`, which stops at block 10's NUL store. (R3, hnul) delete y12's `have` of the src bound: the error is at `refine ite_cases`, because `vrunV` stops at the scan's src probe load. Each error is in its own declaration; **0 errors anywhere else.** | a mutant errs at another step, in another declaration, or more than once | after stage 1 |
| SB6 | **≤ 165 lines** in GreenStrlcpy2.lean, and **≤ 8 builds** (the 3 reds included), P2, each on committed sources, each log gated on 0 home-path lines. So the whole row stays within the price: ≤ 340 lines and ≤ 12 builds, with stage 1's 175 and 4. | more of either | after stage 1 |
