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

## Part (2): the checker (`Brownfield/StepsCheckZN.lean`, by `probes/steps2/mk_zn.py`; Addendum 2), 2026-12-21
| | predicted | measured | |
|---|---|---|---|
| PZ7 | no fact about the memory beyond part (1)'s lemmas and Addendum 1's three | two more, both small and inside `ZP_call`: the NULs move with the index, and an absent dst meets no cell | **FALSE** as worded |
| PZ8 | a script of counted replacements; `chkLetZ`, `chkZ`, `chkLetZ_sound`, `chkZ_sound` unchanged | the script compares the four texts before and after, and refuses otherwise | HOLDS |
| PZ9 | green within the stop rule's 10 builds | the fourth: bf-1347, `saltbuild EXIT=0` at its first build; again as bf-1352 without four `#print axioms` lines of the old checker | HOLDS |

`chkZ_sound`, `callZ_sound` and `cheap_mainZ` rest on propext, Classical.choice and Quot.sound.

**It can fail.** Three copies with one rule too weak each, the declaration that must fail named before the run: `dropOk` that asks nothing of the callee's x
(bf-1353), Z-TEST that learns any tested cell (bf-1354), Z-KNOWN with the box's high x (bf-1355). Each is EXIT=1 with errors in that one declaration
(`dropOk_sound`; `refineZ_sound`; `zkB_sound`), and `sorryAx` in `chkZ_sound`.

**Runs that show nothing.** bf-1348 (the file before the four lines went, a repeat of bf-1347), and bf-1349 to bf-1351 (`no such file`: run before the copies were written).

**What it is not.** No program has been given to this checker. The claims for the unescape loop, the start, and `unesc_x86j_steps_z` are parts (3) and (4) of the price page.
