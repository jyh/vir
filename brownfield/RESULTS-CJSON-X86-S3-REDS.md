# RESULTS-CJSON-X86-S3-REDS: both mutants of block 39's lemma are red and both controls green; the site and the count of the first red were predicted wrong (row 1053)

2026-12-24, the 370th vir head, local branch `row1053`. Predictions pinned at 43fe6210 (PREDICTIONS-CJSON-X86-S3-REDS) before the build. **Build 4 of at most 28: bf-1562, `saltbuild EXIT=1`, three error lines.**
*Note of 2026-12-24, before this branch was published: `43fe6210` is commit `ff7c2b8123fc` of this history (the same change to the same files, equal by `git patch-id --stable`, with the same message). The page wrote the name that the commit had before the branch was carried onto a later base; that name is in no published history. In this history too, each pin is committed before the results that score it.*
**DECLARED** (row 910): the term returns 0 where the C returns nothing.

**What the build shows.** Block 39's lemma, with its own proof text, fails when the statement loses its bound on json, and fails when it claims one step more than the jump spends. It holds with the bound `j ≤ 2^62` (control D; no other bound was built). `RN 1` is false of a term whose head adds 1 to 2^63 − 1.
**What it does not show:** that the lemma of any other block can fail; that a changed TERM fails (T's term is as it was); anything of `kAll` and `cj_srcInRange` but what B says of the count.

## Scores
| id | verdict | measured |
|---|---|---|
| R1 | **HOLDS** | bf-1562: `saltbuild EXIT=1` |
| R2 | **FALSE as pinned; A is red** | Two errors, both `unsolved goals` at line 33 column 32 (the walk, `vrunKNJ`), none at line 34. The goals that Lean prints: `inRange (j + 1) = true`, and `inRange (j + 1) = true ∧ inRange j = true`, each in a context with `0 ≤ j` and no upper bound on j. The page said one error at the new line, the walk not having moved |
| R3 | **HOLDS** | One error at line 57 column 15, `Application type mismatch`: the family gives `RN k` of block 40 and the jump wants `RN (k + 1)` |
| R4 | **FALSE in its count, holds in its second clause** | Three error lines, not two (the two orders of the error form agree: 3 and 3). None in C (63 to 72) or D (74 to 96) |
| R5 | **HOLDS** | `ctl_not_RN` and D's `m39`: each `[propext, Classical.choice, Quot.sound]` |
| R6 | **HOLDS** | 0 `Built` lines in the log |

## What was wrong in the page, and what it means
I wrote that with no bound on json no rule of the stepper applies at block 39's first test, so the walk stops there. It does not stop. The rule for a decided test takes the head's range as a `by` block inside `refine`;
when that block leaves a goal, Lean LOGS `unsolved goals`, admits the goal, and the rule has applied. The walk went on to the end, with two range obligations admitted: json + 1 at the block's first test, and
json + 1 with json at the load behind it (T's check of the index before the copy's load). After that load the context has `json < L`, and everything later in the block closed, the jump too.
The bank of the 369th head had said it in one line (a failing `by` inside `refine` is logged and the walk goes on); I read the stepper's `first` as failing that arm and priced the count on it.
- **A green log cannot hide this:** each admitted obligation is an error line and the build ends `EXIT=1`. bf-1561 has none.
- **The red says more than the page asked:** without the bound, exactly two obligations of block 39 are open, both the range of json + 1 before the block's first load. D closes both with `j ≤ 2^62`.
- **The new line did nothing in any of the three texts** (Lean's linter says so of D's, line 90). It was there to give one error where a walk stops early; no walk stopped early.

## Limits
- One block of 48. The other 47 lemmas have no mutant.
- The error count of a red is Lean's way of logging, and I got it wrong once here; the sites and the printed goals are what the red rests on.
- Read by its author alone.
