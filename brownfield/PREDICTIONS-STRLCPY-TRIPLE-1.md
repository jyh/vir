# STATUS-vir row 537, stage 1: strlcpy's chain and copy loop — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 118th vir head on local branch `brownfield-layer`, at PRICE-STRLCPY-TRIPLE's default (48b7281).
**When this file is committed, no strlcpy proof is in the tree.** The term TL_strlcpy_mc.lean may be generated in the same
commit (generated, never edited). The builder may be a later head; the predictions bind whoever builds.

## The term and its blocks
T at 3359825: `python3 -I tools/llvm2s1.py object-STRLCPY/strlcpy.O0.ll --layer --no-default --movechk --lean
Brownfield/TL_strlcpy_mc.lean --name tl_strlcpy_mc`. Its blocks, by tag:
- 0 entry, 1 if.then;
- 2 while.cond, 3 while.body, 4 if.then5, 5 if.end, 6 while.end.loopexit, 7 while.end;
- 8 if.end6, 9 if.then9, 10 if.then12, 11 if.end13;
- 12 while.cond14, 13 while.body16, 14 while.end17;
- 15 if.end18, the chain's default under `--no-default`.

The probed slots are `['dst.addr', 'src.addr']`.

## Stage 1's scope
The chain facts, the state, blocks 0–7, and the copy loop (2, 3, 5, with 4 and 6 its exits). Block 8's triple is a PREMISE,
as x16 took block 21. The frame is `RegionAt s Ls fs ∗ RegionAt d Ld g`. Every value slot is universally quantified except
dsize, nleft and the three offsets.

## Predictions
| id | prediction | falsified if | written |
|---|---|---|---|
| SA1 | `sl_chain : tl_strlcpy_mc_body = chain 0 (splitN 64 tl_strlcpy_mc_body).1 (splitN 64 tl_strlcpy_mc_body).2 := rfl`, with `.1.length = 15` by rfl and the default equal to block 15's body by rfl. | any rfl fails | blind |
| SA2 | The copy loop closes by induction on nleft.toNat, with this invariant at while.cond: o_src = o_dst = dsize − nleft.toNat, 1 ≤ nleft.toNat ≤ dsize, and ∀ j, 0 ≤ j < o_src → `BitVec.ofInt 8 (fs (s + j)) ≠ 0`. It uses StepperV's `ite_cases` at the break test, one trip per declaration, and **no new stepper rule** (0 lines changed in Stepper, StepperV, Green). | a rule must be added; a limit raised; the invariant needs another conjunct | blind |
| SA3 | `vstep`'s `first` picks `ldL` for every src load and `stR` for every dst store (and the dst probe's load, by `ldR`), with no `refine ldL/ldR/stR` written in the stage-1 file. | an explicit region rule is needed anywhere | blind |
| SA4 | **The red:** a one-line mutant that deletes the "no zero in src[0, o_src)" conjunct from the loop lemma's hypotheses fails at the src load's bound (o_src < Ls is no longer derivable from hnul), in the loop body's declaration only. | it fails elsewhere, or not at all | blind |
| SA5 | ≤ 170 lines for stage 1; ≤ 6 builds, P2, each on committed sources, each log gated on 0 home-path hits. | more of either | blind |
