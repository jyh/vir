# STATUS-vir row 533: adler32_z's safety carried to S1 — predictions, pinned BEFORE the Lean file exists

Written 2026-12-01 by the 116th vir head on local branch `brownfield-layer`. Row 530 proved `adler_safe` at L2 (RESULTS-ADLER-TRIPLE).
NoStick.lean's `s1_nostick` is generic: from a C2 program's L2 safety (no fault, every reached `ret` evaluates) it concludes that
every stuck state of the S1 run of `lowerT e` is `done`. `green_nostick` instantiated it for sum_copy. **When this file is committed,
Brownfield/AdlerS1.lean does not exist.** The writer is also the builder.

## The object
`Brownfield/AdlerS1.lean`: `adler_nostick (adler b len) (L) (f) (hlen) (hL) (σ σf) (hσ : RegionAt b L f σ) (hd) (hwf) :
∀ k t, IRN k (.run (tl_adler adler b len) [] [], σ ⊎ σf) t → stepIR t = none → ∃ v σ', t = (.done v, σ')`. That is, in any
disjoint frame, the S1 run of T's OWN term for adler32_z never sticks except at `done`. It uses `adler_safe`, `s1_nostick`, and
RefuteAdler's `frag_adler`/`lift_adler` (both by `rfl`, already built in bf-102).

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| AN1 | `adler_nostick` closes in at most 10 proof lines, at the default limits, on [propext, Classical.choice, Quot.sound], on its first build. | the bf log; `wc` | an error, a raised limit, another axiom, or more than one build | blind |
| AN2 | Its red is already built: `adw` (RefuteAdler.lean) is the S1 run of the same term that STICKS one cell short (len 16, 15 cells), and `adw16` (attempts/AdlerRedControl.lean) reaches `done` at 16 cells. So the S1 claim and its red differ in one cell, and no new red is owed. | the two theorems' statements | either theorem not about `tl_adler`'s S1 run from an alloc'd region | blind |

**What would show this file wrong:** a row edited after AdlerS1.lean is committed.
