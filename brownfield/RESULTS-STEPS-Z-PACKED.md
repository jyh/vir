# RESULTS-STEPS-Z-PACKED (STATUS-vir row 1034; predictions pinned at a9d1f090)

## Part (1): the count of NULs (`Brownfield/ZeroCount.lean`), 2026-12-21
| | predicted | measured | |
|---|---|---|---|
| PZ1 | the six lemmas as the table says, no premise added | as stated: `ZN.le`, `ZN.past_nul`, `ZN.past_byte`, `ZN.learn`, `ZN.store`, `ZN.weaken` | HOLDS |
| PZ2 | green within 3 builds | 2: bf-1344 red (one tactic, `ring`, that these files do not import, at two places), bf-1345 `saltbuild EXIT=0` | HOLDS |
| PZ3 | the three standard axioms at most | nine names printed in bf-1345, each within propext, Classical.choice, Quot.sound | HOLDS |
| PZ4 | two closed counterexamples | `past_byte_needs`: past the last NUL with x kept, no cell is left for the one zero. `learn_needs`: with x = 0 the known cell need not be among the Z | HOLDS |
| PZ5 | not vacuous | `ab_0` (x = 2, Z = 4, nz = 1), and `ab_walk` through the five steps to x = 0, Z = 0 | HOLDS |

**What it is not.** No checker uses ZN yet, and no bound is proved with it. Part (2), nz carried along a path in both soundness proofs, is where the price page
puts the first risk. 2 of the 10 builds of the stop rule are spent.

## The three lemmas that part (2) rests on (Addendum 1, pinned at bdb4e505), 2026-12-21
PZ6 **HOLDS**: `ZN.steps`, `ZN.steps_le` and `ZF.store` as stated, green at the first build (bf-1346), each within the three axioms. 3 of the 10 builds are spent.
PZ7 waits for part (2).
