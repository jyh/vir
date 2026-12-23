# STATUS-vir row 612: a WEIGHTED stage-3 planner — its rules pinned BEFORE the tool reads any block but m2's two fitted arms

Written 2026-12-02 by the 138th vir head on local branch `brownfield-layer`, after RESULTS-STEP-PROFILE (c0ee5b7).

**When this file is committed,** tools/weighted_planner.py is unwritten, and no block's weighted cost has been computed. What has
been read so far:
- RESULTS-CUT-PLANNER, the blocks' raw and free counts;
- bf-346, m2 b9's `t ≠ 0` arm and m2 b8's arm.

## The rules (pinned; every number is DERIVED by the tool from logs/bf-346.log through tools/step_cost_table.py, none typed)
**Prims:**
- for an `ite`, the `.prim` nodes in its condition;
- for a `letOp`, the prims over ALL its operands (the stepper's `inRL` checks the list);
- for a `letE`, the prims in its bound atom.

**Weights W(kind, p):**
- a class bf-346 measured: the MEAN of its increments;
- an unmeasured p ≥ 1 for ite, load or store: W(kind, 2) × 2^(p − 2) (the table's reading: one more nesting about doubles a step);
- letE or `.m` at p ≥ 1 (unmeasured): W(load, p), the same `hinr` fallback;
- any other memory op (free, alloc): W(store, p).

**Ites:**
- An ite whose condition has no prim, or is `not[…]` with no other prim, is SPLIT: both arms are walked in one declaration
  (`srcR_iteB`). Its own weight is W(load, 0), a `rfl` check. A split is UNMEASURED; this is an assumption.
- Every other ite is DECIDED from context: its weight is W(ite, p), and only its costlier arm counts. The stepper walks one arm, and
  the planner does not know which.

**Leaves and the entry:**
- a JUMP leaf costs y8R's close (dfull − d12);
- a `ret` leaf costs y9R's (efull − e10);
- the entry costs mean(e0, d0).

**COST(block)** = the entry + the tree: a node's weight plus its child, the max of a decided ite's arms, or the sum of a split ite's.
It is one declaration's cost under vstepRSN. **θ = 200000**, the default `maxHeartbeats`. A block is FLAGGED iff COST ≥ θ.

**Sets:** RESULTS-CUT-PLANNER's, parsed from PREDICTIONS-CUT-PLANNER by tools/cut_planner.py.
- m2 b8 and b9 are EXCLUDED from the score: they fitted the weights.
- A flagged negative is read against its Src file before scoring, as in row 610.

## Predictions
| id | prediction | falsified if |
|---|---|---|
| WP1 | **The fit reproduces (a control on the tool's walk):** COST(m2 b9) is within 5% of efull and ≥ θ; COST(m2 b8) is within 5% of dfull and < θ. | either is off by more than 5%, or on the wrong side of θ |
| WP2 | **All 4 positives are FLAGGED:** crc32 b4, strlcpy b3, adler b18, adler b24. | a positive with COST < θ |
| WP3 | **No negative is FLAGGED** (of the 85, after the read). | a negative with COST ≥ θ that the read does not move |
| WP4 | **The highest negative is D6 b12**, m2 b8's twin (the same C statement), within 5% of COST(m2 b8). | another negative is higher, or D6 b12 is more than 5% off |
| WP5 | **sum_copy b4 (REPORTED) is NOT flagged.** Its failure was the kernel's, which an elaboration model does not see. | COST(sum_copy b4) ≥ θ |

**Limits, stated before the run:**
- The weights come from ONE stepper (vstepRSN, SrcRN) and two arms.
- crc32's and strlcpy's stage 3 may have used other steppers (the tool prints which file each positive's Src lemma is in; it does
  not re-weight).
- A split's cost and a guard decided TRUE are unmeasured.
- The kernel is excluded.

**What would show this file wrong:** a rule or row edited after the tool's first counting run.
