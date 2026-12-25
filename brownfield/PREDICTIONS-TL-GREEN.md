# STATUS-vir row 513: BF5's green theorem over T's LAYER term — design and predictions, pinned BEFORE any proof

Written 2026-11-30 by the 112th vir head on local branch `brownfield-layer` (after RESULTS-T-LAYER and its Addenda 1–2). **No proof
file for this row exists when this file is committed.** The writer is also the builder, so each row is a COUNT read from build
logs and git.

## What it needs (read from the tree)
- L2's program logic has no rule for a layer operator. `letOp_rule` takes an `OpTriple`, and l2/VIRL2 states one per region
  operation (`load_at`, `store_at`, `free_at`, `alloc_axiom`) and none for `Op.m`.
- The layer term of sum_copy (`TL_sum_copy.lean`) holds its counters and its sum as `bits 32`, its index as `toInt_s 64` of a
  `sext`, and its two additions as `chk addNsw 32`.
- Green.lean and GreenP.lean prove BF5 over the `int` term, by OBJECT-L2 §5's rules in sequence, with an induction on the remaining
  trip count for the loop.

## The design (DEFAULTS)
- **One generic rule, `mop_at`:** for any `q` and constant arguments whose `MOp.apply` is `some c`, the operator answers `c` and
  leaves the store unchanged. It is a frame-free `OpTriple`, read off `opStep`'s `.m` case. It is never written per operator.
- **The contract is BF5's own:** `src` is a live region of length L ≥ min(n, 16) whose cells are in 0..255, and n is any i32. The
  conclusion is BF5's, with the answer read through `toInt_s 32`.
- **The order:** first `mop_at`, then the straight-line prefix, then the loop by the same trip-count induction, and last the
  carry to S1 by `tl_s1_sum_copy`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| G1 | `mop_at` is ONE lemma for every `q`, and it closes in ≤ 2 builds. | the bf logs that add it | a per-operator lemma is needed, or > 2 builds | blind |
| G2 | BF5 over TL_sum_copy closes in ≤ 25 bf builds after `mop_at`. | `saltbuild EXIT=` lines in the bf logs of this row | > 25 builds, or not closed in 3 vir heads | INFORMED (GreenP's own record) |
| G3 | The `chk addNsw` no-fault side conditions arise at exactly 2 sites, the loop counter and the sum, and each closes from the loop bound (≤ 16) and the cell bound (≤ 255). | the proof's `mop_at` uses on a `chk` | any other site needs one | blind |
| G4 | **Red first:** the same statement over TL_plant_R1 is refuted (a run under the contract that faults), as the spike's `r1_refuted` refutes it over the `int` term. | a kernel-checked refutation on TL_plant_R1 | it cannot be refuted | INFORMED (the spike's R1 result) |

**Scoring:** at G2's close, or at 3 vir heads, whichever comes first. **What would show this file wrong:** a row edited after the
first proof file of this row is committed.
