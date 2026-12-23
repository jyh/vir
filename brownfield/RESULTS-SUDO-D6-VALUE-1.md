# STATUS-vir row 548, D6 value stage DV1: results against PREDICTIONS-SUDO-D6-VALUE-1 (356c5cb)

Written 2026-12-01 by the 122nd vir head on local branch `brownfield-layer`. The order of commits:
- predictions (356c5cb);
- the first cut (897e8c0);
- bf-171 GREEN at its first build;
- the two reds pinned to their lines (d289f86);
- bf-172 and bf-173, 5 and 16 s after d289f86.

## The result
`Brownfield.SD.d3V` (with `d10V` and `d9V`) is **GREEN at the first build** (bf-171, `saltbuild EXIT=0`, 0 errors in both orders,
`[propext, Classical.choice, Quot.sound]`). **D6's inner loop writes one argument's unescape after what is already written.** From
block 3 with `P ++ (unesc (bytes of from in [o, z)) ++ R) = S` and user_args = `put ua P fu`, every run reaches one of two places:
- the argument's end (block 13) with `P' ++ R = S` and user_args = `put ua P' fu`; or
- NULL in the loop (block 11) at t = D with P' a proper prefix of S.

This holds for every argument start s, least zero z and later output R. V1's spec (unesc, put, put_snoc, the byte read-backs) is
reused unchanged.

## Scores
| id | measured | verdict |
|---|---|---|
| DW1 | d3V closes on the pinned design (invariant with R carried, s ≤ o ≤ z, NoZr in [s, z), premises H11d and H13), by strong induction on (z − o).toNat, on the three axioms. | **HOLDS** |
| DW2 | **0 library lines:** `git diff 356c5cb d289f86` over GreenUnesc1, GreenUnescV1, GreenUnescD6, Stepper and StepperV is empty. V1's spec is reused by import. **New:** `TVd`, `NoZr`, `H11d`, and **0 helper lemmas**. d9V and d10V are block lemmas, as V1's u7V and u8V were. | **HOLDS** |
| DW3 | **The case tree is u1V's, block for block.** `ite_cases` appears **7 times, and every Boolean is used** (blocks 3, 4, 5, 6, 7, 8 and 10; 0 discarded). | **HOLDS** |
| DW4 | **166 lines ≤ 220. 3 builds ≤ 6** (1 proof, 2 reds), each `ticket P2` on committed sources in the existing built tree. | **HOLDS** |
| DW5 | **A** (R dropped from H10o, :83): **bf-172, FOUR errors at :87, :117, :143 and :150, as pinned.** :117 is the pinned kind ("rewrite … did not find an occurrence"), and the other three are type mismatches. The escape path stays green. **B** (NoZr unused at from[1] = 0, :138): **bf-173, ONE error at :138**, "omega could not prove the goal", as pinned. | **HOLDS** |

**DV1 whole: 5 of 5 predictions HOLD**, with one file of 166 lines and 3 builds. It came from the transplant of u1V, and the
only thing that changed is the R that DV1's invariant carries.

## What DV1 does NOT claim
- The outer loop, the separator, the tail, or the claim: that is DV2. H11d and H13 are premises there, discharged by the outer
  loop's invariant.
- That T is correct: the proof is about TL_unesc_packed_fixed_mc as printed.

**What would show this file wrong:** a figure that does not re-drive from bf-171..173 and the shas named, or a red that is not its
one-line `diff`.
