# STATUS-vir row 611: a STEP PROFILE of stage-3 cost — pinned BEFORE the profile is built or read

Written 2026-12-02 by the 138th vir head on local branch `brownfield-layer`, after RESULTS-CUT-PLANNER (a58a480).

**When this file is committed,** attempts/StepProfileM2.lean has been generated and not built, and no heartbeat of it has been
read.

## Why
RESULTS-CUT-PLANNER found that a step count cannot order stage-3 cost:
- bf-330's c10 holds ONE arm of m2's default (tag 9, y9R's `t ≠ 0` arm): ten steps, 6 free. It crosses the per-declaration budget.
- y8R (m2's block 8) walks a 12-step arm, also 6 free, and is green whole.

This measures WHERE y9R's arm spends its budget, step by step, against y8R's.

## The instrument (tools/mk_step_profile.py → attempts/StepProfileM2.lean; scored by tools/step_profile_score.py)
- **The header** is the committed probe's (attempts/SrcMvY9Probe.lean, at the sha bf-330 built), up to its first theorem. After the
  imports it adds:
  - `import Mathlib.Util.CountHeartbeats`;
  - `set_option Elab.async false` (without it a reading is the header only: a seat card);
  - `set_option debug.skipKernelTC true`, so a reading is ELABORATION alone, which is what `maxHeartbeats` bounds. This is a
    measurement file only; it is unsound by design.
- **Every theorem is under `#count_heartbeats in`** (maxHeartbeats 0 inside, so nothing times out).
- **e0 … e10:** the probe's cuts c1 … c10 with their bodies byte-equal, plus e0 (zero steps). **efull:** the probe's cfull, the
  arm whole.
- **d0 … dK:** y8R (Brownfield/S2B/SrcMv.lean, its present text) cut after k iterations of vrunRSN's own step. y8R's
  `vrunRSN FatMv_subst` is replaced by `(try vnorm FatMv_subst)` plus k × `any_goals (vstepRSN; try vnorm FatMv_subst)`, then
  `all_goals sorry`. That is vrunRSN's macro (SrcRN.lean) unrolled k times. K is T's longest arm of m2 b8, read from
  tools/cut_planner.py (12), not typed. **dfull:** y8R verbatim.
- **Increments:** Δe_k = e_k − e_(k−1) and Δd_k = d_k − d_(k−1). A reading is in `#count_heartbeats`' units, comparable to
  `maxHeartbeats` 200000.
- The build runs at P2 (O111), one logged audit.

## Predictions
| id | prediction | falsified if |
|---|---|---|
| SP1 | **The instrument reproduces bf-330 (the controls):** e9 < 200000 ≤ e10, efull ≥ 200000, and every d_k and dfull < 200000. | any of the four fails. Then the counts do not measure what crossed, and SP2–SP5 are void. |
| SP2 | **y9R's arm GROWS:** mean(Δe6 … Δe10) ≥ 2 × mean(Δe1 … Δe5). The later steps cost more, as F1 (a cut after step 5) suggests. | the ratio < 2 |
| SP3 | **y8R's walk is cheaper:** d12 − d0 < (e10 − e0) / 2, though y8R walks two more steps. | d12 − d0 ≥ (e10 − e0) / 2 |
| SP4 | **The entry is not the cause:** e0 < 100000 (goRR, `unfold mvRet` and the first vnorm use under half the budget). | e0 ≥ 100000 |
| SP5 | **The nested offset carries the cost:** the largest Δe_k is at k ∈ {6, 8, 10}, the three steps whose operand holds `add[add[x.3, (1,)], (-1,)]` (the inner guard, the depth-3 probe load, the final store). | the largest Δe_k is at k ∈ {1, …, 5, 7, 9} |

**What would show this file wrong:** a row edited after the build's log is read, or an e_k body that differs from the probe's c_k.
