# STATUS-vir row 521, step 3: what stops the code's byte count at a free a? — predictions, pinned BEFORE the probe

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`, after RESULTS-TARGET-B2's TB5 was falsified. At a
free a, `S3.bytes (Cu a) (allCode …) = 1274` did not close in three builds (bf-066 to bf-068). At a free a, `needW main`, the
table's needs and stubHead's bytes close by `rfl`, and at a = 5 the byte count closes by `decide`. This step is a PROBE that
localises the wall. It is not a fourth attempt by the same method. **When this file is committed, no probe exists.** The writer is
also the builder.

## The probe (attempts/FreeAProbe.lean, not part of the library; one audit build; maxRecDepth 200000, heartbeats BOUNDED at 4,000,000)
- (P1) `#reduce fun a : Int => (allCode (Cu a) …).length`, the number of instructions at a free a;
- (P2) `#reduce fun a : Int => (allCode (Cu a) …).map (AI.size (Cu a))`, each instruction's size at a free a;
- (P3) the same list at a = 5, for comparison.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| FP1 | P1 prints a numeral: the list's spine does not depend on a (needW's `rfl` suggests the code's shape does not). | the bf log | P1 prints a term that mentions `a`, or times out | blind |
| FP2 | P2 prints a list in which at least one element is NOT a numeral. It is stuck on a term that mentions `a`. So some size inspects the value. | the bf log | every element of P2 is a numeral (then the wall is the SUM's evaluation, not a size) | blind, low confidence |
| FP3 | P3 prints a list of numerals summing to 1274, as long as P1's numeral. | the bf log, summed by a script | a different length or sum | blind |
| FP4 | The probe completes in 1 build, with no timeout at the bound. | `saltbuild EXIT=` | a timeout or a second build | blind |

**What would show this file wrong:** a row edited after the probe file is committed.
