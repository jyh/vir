# STATUS-vir row 521, step 3b: the free-a byte count by the probe's own transparency — predictions, pinned BEFORE the build

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`, after bf-070 (attempts/FreeAProbe.lean, PREDICTIONS-
TARGET-B3). What bf-070 measured:
- `#reduce` (which unfolds at transparency `.all`) gives the instruction count at a free a as `fun a => 94`;
- the per-instruction sizes at a free a come out as a list whose printed elements are all numerals;
- the printer ELIDED the list's tail (`⋯`), so FP2 and FP3 are unmeasured.
The three failed `rfl`s (bf-066 to bf-068) ran at the elaborator's DEFAULT transparency. Hypothesis: the wall is transparency, not
a value of `a`. **When this file is committed, the files below do not exist.** The writer is also the builder.

## The build (one audit build of attempts/FreeAProbe2.lean; maxRecDepth 200000, heartbeats BOUNDED at 4,000,000)
- `set_option pp.deepTerms true`, then P2 and P3 again, so the whole lists print;
- `#reduce` of the SUM of the sizes at a free a (P4) and at a = 5 (P5);
- `theorem bytes_u_all (a : Int) : S3.bytes (Cu a) (allCode …) = 1274 := by with_unfolding_all rfl` (P6), which is the
  equation at `.all` transparency, the probe's own.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| FP5 | P2 and P3 print in full: 94 numerals each, the same list, with values only in {1, 5, 6, 15}. P4 prints `fun a => 1274` and P5 prints `1274`. | the bf log, the lists summed and compared by a script | any element not a numeral, the two lists different, or a sum other than 1274 | blind |
| FP6 | P6 closes within the bound, and `#print axioms bytes_u_all` lists at most propext, Classical.choice and Quot.sound. | the bf log | a timeout, an error, or another axiom | blind, moderate confidence |
| FP7 | 1 build. | `saltbuild EXIT=` | more than 1 | blind |

If FP6 holds, the every-a theorem (attempts/ConcreteEveryA.lean) moves into the library on `bytes_u_all` in a separate build. If
FP6 fails, the wall is not transparency alone, and the next step is a size lemma.

**What would show this file wrong:** a row edited after the build file is committed.
