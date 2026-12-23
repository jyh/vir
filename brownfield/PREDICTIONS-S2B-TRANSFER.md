# STATUS-vir row 572: crc32_z's L2 value carried onto S2B's typed instance through S1. Predictions pinned before any Lean of it

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`, after row 571 (RESULTS-S2B-STATICS 35f5619:
`cv_link`, the typed instance equals `eCv'` up to annotations).

## Why S1, not a new lemma
`Triple` (l2/VIRL2/Logic.lean) is stated over ⟶₂ on the annotated term. S2B's `compile_refines_noovf` speaks of ⟶₂ runs of
`instL 0 vs (eTy crc len)`, and rows 565/567 speak of `eCv'`. S1 (compiler/VIRC) already relates ⟶₂ to the IR run of `lowerT e`,
both ways:
- `s1_refines`: a ⟶₂ `ret` gives an IR `done (valOf w)`;
- `s1_converse`: an IR `done v` gives a ⟶₂ `ret` with `valOf w = v`.

Each needs only `Fragment.ok e` (`wfB 0` and `fnOk`). The IR has no annotations, so two terms with one `lowerT` have one IR run.
**So no ⟶₂ annotation-erasure lemma is needed, and none is written.**

## The object (Brownfield/S2B/TransferCv.lean)
- `cv_lowerT_link : lowerT (instL 0 [cap g, cap b] (eTy crc len)) = lowerT (CVS.eCv' crc b len g)`, by `rfl`.
- `Fragment.ok` for both closed instances, by `rfl`.
- `cv_value_typed`: under row 567's hypotheses (hlen, hinit) and Triple's (P σ, Disj, WF), every ⟶₂ run of the TYPED instance that
  reaches `ret a` with `eval a = some w` has `valOf w = valOf (bits64 (crc32Val crc fb b len))`. Its store is `σq ⊎ σf` with both
  regions intact.

## Predictions
| id | prediction |
|---|---|
| TR1 | `cv_lowerT_link` and both `Fragment.ok` facts by `rfl`, for every crc, len, g and b. |
| TR2 | `cv_value_typed` is GREEN on `[propext, Classical.choice, Quot.sound]` at most. Its proof cites `s1_refines`, `s1_converse` and `CVV.crc32_cv_value` and no new ⟶₂ lemma. |
| TR3 | **Budget:** ≤ 70 lines, ≤ 3 builds at P2. |

**What would show this file wrong:** a closed instance that fails `Fragment.ok` (a free variable left by `instL`, or a function value
with an environment); `s1_converse`'s store differing from `s1_refines`'s (the two `σ'` would not meet); a row edited after the
first build.

**Not claimed:** safety (no-fault) of the typed instance. `s1_refines` takes a fault to a stuck IR run, and this row writes no
converse for that; partial correctness only, like the S2B chain.
