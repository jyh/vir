# STATUS-vir row 534, stage 5: the VALUE red, refuted at L2 by T's own run — price and predictions, pinned BEFORE any proof

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`, at PRICE-ADLER-VALUE's stage 5 ("a red: the result's
value refuted by one concrete run at a wrong spec (for example, without the final MOD)"), after stage 4 (853536a). **When this file
is committed, no stage-5 proof is in the tree.** The writer is also the builder.

## The price (the machinery the original price did not name)
- Row 530's red (`adler_refuted`) uses `s1_nostick`, which carries SAFETY only.
- A VALUE red needs `s1_value`: when no L2 run faults and every reached `ret a` evaluates to a w with P w, every stuck state of the
  S1 run of the lowering is `.done (valOf w)` with P w. Its proof is `s1_nostick`'s, keeping the postcondition through
  `s1_refines`' finishing clause, which already carries `valOf w`.
- About 30 generic lines plus about 40 for the red: 3–5 builds at P2. DEFAULT: taken.

## The red
- **Input:** a0 = 65530 (an INVALID low half; stage 1 shows a0 is free), b0 = 0, len = 1, one cell of 0 at buf = 0. That is the
  store `alloc 1` makes from the empty store, as row 530's red.
- The code's result is (65530 mod 65521) | (65530 mod 65521) << 16 = 9 · 65536 + 9.
- **The wrong spec, "without the final MOD":** 65530 · 65536 + 65530.
- **The claim:** `adler_value_refuted : ¬ Triple (RegionAt 0 1 (fun _ => 0)) (eAdler 65530 0 1) (PostV 0 1 (fun _ => 0) (BitVec.ofNat 64 (65530 * 65536 + 65530)))`.
- **The control:** the same input under the RIGHT spec is `adler_value`'s instance, so the refutation discriminates the spec, not
  the input.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| VE1 | `s1_value` closes generically (no program named) on at most the three axioms, in ≤ 40 lines, by s1_nostick's route. | the bf log; `wc -l` | > 40 lines, a program named, or a fourth axiom | blind |
| VE2 | T's own S1 run from `alloc 1`'s store ends at `.done (bits 64 (9 · 65536 + 9))`, by kernel `decide` (as row 530's `adw`), under the same `set_option`s as `adw` (maxRecDepth, maxHeartbeats 0) and no others. | the bf log | a different value, a stick, or a further raised limit | blind |
| VE3 | `adler_value_refuted` closes on the three axioms by row 530's route: alloc_axiom, then the Triple, then `s1_value`, then the run. | the bf log | the theorem does not close, or a fourth axiom | blind |
| VE4 | **The control:** `example : Triple (RegionAt 0 1 (fun _ => 0)) (eAdler 65530 0 1) (PostV 0 1 (fun _ => 0) (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 65530).toNat (fun _ => 0) 0 1)))` closes from `adler_value` in one line, and `decide` shows that adlerVal there is 9 · 65536 + 9. | the bf log | either fails | blind |
| VE5 | At most 5 builds, P2, each on committed sources, each log gated on 0 home-path hits. | the logs | more than 5 | blind |

**What would show this file wrong:** a row edited after a stage-5 proof file is committed.
