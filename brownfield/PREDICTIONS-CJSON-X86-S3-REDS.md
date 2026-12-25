# PREDICTIONS-CJSON-X86-S3-REDS: the reds of stage 3 of cJSON's x86 half; block 39's lemma three more times, and a term that has not `RN 1` (row 1053)

Written 2026-12-24 by the 370th vir head, on local branch `row1053`, before the build. Builds 1 to 3 gave stage 3 (RESULTS-CJSON-X86-S3: `cj_srcInRange`, bf-1561). **This is build 4 of at most 28**; stage 3 is priced at 4 to 9.
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**Why.** RESULTS-CJSON-X86-S3 says under Limits: no red yet. Every statement of stage 3 is green and read by its author alone; nothing shows that a block's lemma can fail.

**Read before this page was written:** block 39 and block 13 of T's term, printed from `tools/cjson_inductive.py`'s `term()`; the stepper `vrunKNJ` and its rules (S2B/SrcRK.lean); `hinr` and `ctl_not_inR` (S2B/SrcR.lean).
Block 39 begins with T's guard on json + 1 (`if (json + 1) = 0`), BEFORE its first load. Nothing of this file has been elaborated.

## What is built
`attempts/CjsonS3Reds.lean`, one file, four namespaces, an audit build of the file alone. It imports S2B/SrcCj.lean and edits nothing.
The text of A, B and D is `b39`'s own with ONE line more, after the walk: `all_goals (show RN _ (.app FatC _, _))`, which says that every goal the walk leaves is a jump.
- **A, mutant:** the statement without `j ≤ L` (`KIa`: 0 ≤ into ≤ json, and no more).
- **B, mutant:** the count. Block 39 at k + 2 from the family at k.
- **C, control:** `ctl_not_RN (σ) : ¬ RN 1 (.ret (.prim .add [2^63 − 1, 1]), σ)`, from `ctl_not_inR`.
- **D, control:** A's text with `j ≤ 2^62` in place of `j ≤ L` (`KId`).

## Predictions
| id | prediction |
|---|---|
| R1 | The build ends `saltbuild EXIT=1`. |
| R2 | **A is red, ONE error, at line 34** (the new line). With no upper bound on json the sum json + 1 in block 39's first test is not shown in range, no rule of the stepper applies, the walk does not move, and the goal that is left is the block's first test and not a jump. The error's text shows that test. |
| R3 | **B is red, ONE error, at line 57** (`b39`'s closing line). The walk ends at the one jump of block 39, the new line passes, and the family at k does not give block 40 at k + 1: a mismatch of the two counts. |
| R4 | **No other error:** the log has two error lines, counted in both orders of Lean's error form, and none in C (lines 63 to 72) or D (lines 74 to 96). |
| R5 | `ctl_not_RN` and D's `m39` are each on `propext`, `Classical.choice`, `Quot.sound` or fewer; neither prints `sorryAx`. |
| R6 | The import is not built again: the log has no `Built` line for a module of `Brownfield`. |

The line numbers are the file's at the pin, read by `grep -n` for its two marks (SITE A, SITE B) and its namespaces.

## What would show this page wrong
- **A green.** Then block 39 needs no bound on json for its range, my reading of the first test is wrong, and stage 3's statement carries a premise that this block does not use.
- **D red.** Then A's red says nothing about the bound: the text with the new line fails for another reason. D is there for this.
- **B green.** Then a jump spends no step, the induction over the count proves more than it should, and `kAll` is in doubt.
- **More errors than two, or an error at another line.** The count is the weakest part of this page: at a goal that is no jump Lean's `exact` logs more than one thing, which is why the new line stands before it. B's one error rests on my reading that the mismatch of the counts is found at the first argument of `jS`, before the two `rfl`.

## What this build does not show
- That the lemma of any block but 39 can fail, or that the 47 others need their bounds.
- That a TERM which leaves the range fails: T's term is not changed here. A shows that the statement's bound is used; C shows that `RN` is false of a term whose head leaves the range.
- Anything about `kAll` or `cj_srcInRange` but what B says of the count.
- The heartbeats of any lemma.

## What the build decides
- **As predicted:** stage 3 is done in 4 builds of the 4 to 9. Next is S12 (typing, statics, transfer).
- **A or B green, or D red:** written as a finding in the results page before anything else of row 1053 goes on.
