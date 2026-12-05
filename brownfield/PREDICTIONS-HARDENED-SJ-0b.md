# PREDICTIONS — STATUS-vir row 743, sum_copy's stage 0b REDONE (SJ-0b): the value triple over the hardened term, both causes fixed

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the regenerated object exists and before any
Lean for it. SJ-0 (RESULTS-HARDENED-SJ-0) was RED at its first build for two causes, both read from bf-543 and the terms; this pin
fixes both in the generator and predicts the regenerated file. The red's site is fixed in a dated addendum before it is built.

## What changed (tools/mk_sumcopy_fcvj.py, edited and committed with this pin; `diff` of its output against SJ-0's: +73 / −5)
- **Cause 1:** each `letIteT_rule` step's simp gets the fact in BOTH address forms: `hfi` at `p + (0 + i)` and `hf (p + i)`.
- **Cause 2:** greenF steps T's poison fill at block 0's head: **16 × (`letRet_rule`, the plain simp line, `stR (j := k) (w := -1)`,
  the plain simp line), k = 0..15**, between the tag test and the `16 < n` test. `PostF` states buf's contents existentially
  (`∃ g, RegionAt pb 16 g`) and `fromTag3F … _` infers the buffer, so the plain proof after the fill is unchanged.
- The probe regenerates byte-identical (`cmp` 0). The dry run's open census: 21 REDECLARED, every one against the two SJ-0 objects
  this pin replaces or reproduces (GreenSumCopyFcvJ 15, SumCopyFcvjProbe 6); no other finding.

## Predictions
| id | prediction |
|---|---|
| HT1 | GreenSumCopyFcvJ, regenerated in place, byte-equal to the dry run (343 lines). |
| HT2 | GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `SFJ.loopF` and `SFJ.greenF` on the three axioms; **greenF's statement is the plain `SF.greenF`'s byte for byte** (names normalised): the hardening adds no premise to sum_copy's claim. The named risk: greenF gains 64 tactic steps in one declaration (a risk for its heartbeat budget). |
| HT3 | **The red** (attempts/GreenSumCopyFcvJMutB.lean, audit): the read-back step's simp without its upper-bound facts (`hfi.2`, `(hf (p + i)).2`): **ONE error, `unsolved goals`, at that step's `by`** (column 29, the column bf-543 measured for this step's shape); the line in the addendum. |
| HT4 | ≤ 3 logs for this pin at P2 (row 743's stage 0 then ≤ 4 with bf-543). `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists exactly two files: tools/mk_sumcopy_fcvj.py (edited in this pin's own commit) and Brownfield/GreenSumCopyFcvJ.lean (the object this pin regenerates). |

## What would show this file wrong
a fill store `stR` cannot take (the store's operand shape differs from block 4's); a heartbeat limit in greenF; a premise the claim
needs beyond the plain one's; this file edited after the object exists, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 13:23 PST, before the red is built)
- **bf-544** (`saltbuild EXIT=0`): GREEN at the FIRST build, 0 errors in both orders, 0 `sorry`; `loopF_exit`, `loopF`, `greenF`
  on [propext, Classical.choice, Quot.sound]; greenF's statement (3 lines) `cmp` 0 against the plain `SF.greenF`'s. The 64 added
  steps stayed inside the heartbeat limit (no option raised).
- **The red** attempts/GreenSumCopyFcvJMutB.lean: line 168 (the read-back step, the second `letIteT_rule`) with `hfi.2` and
  `(hf (p + i)).2` removed (`diff`: that line only). **HT3's site: :168:29**, the step's `by`, by codepoint column from the file.
  No prediction moves.
