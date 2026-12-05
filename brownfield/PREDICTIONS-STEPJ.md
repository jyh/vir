# PREDICTIONS — STATUS-vir row 736: the steppers learn T's `--poison-join` statement (PRICE-HARDENED-COUNT route step 1)

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE any object exists.

## The objects
- `Brownfield/S2B/StepJ.lean` (generic, names no program): `letIteT_rule` restated in `Brownfield.SJ` (row 734's, which lives in
  a program file); `srcR_pj` (SrcRJ's `srcR_letE` + `srcR_iteB` + `pj_head_ret` packaged: the poison statement is in range
  when its condition is, the else arm is, and the rest at 0 is); the tactics `vstepVJ`/`vrunVJ` (`vstepV`, then `letIteT_rule`
  with the test closed by `vstepV`'s own `simp … <;> vomega` over the context) and `vstepRSNJ`/`vrunRSNJ` (`vstepRSN`, then
  `srcR_pj` with `hinr`, then `srcR_ret`, and an `omega` for a contradictory load bound).
- The CONTROL `attempts/StepJCtl.lean` (audit): row 734's two hand-stepped proofs, GreenCaresSizeCvJ's `z1` and SrcZj's `z1B`,
  copied with their hand steps for the poison statement REMOVED and `vrunV`/`vrunRSN` replaced by `vrunVJ`/`vrunRSNJ`; `z1`
  keeps the two byte facts `hbc`, `hbc'` in context (the stepper cannot invent an address).

## Predictions
| id | prediction |
|---|---|
| SJ1 | StepJ.lean GREEN at its first build; `srcR_pj` within the three axioms. |
| SJ2 | The control GREEN: both proofs close with the extended steppers and no hand step for the statement. |
| SJ3 | **The red** (attempts/StepJCtlMutB.lean, audit): the control with `hbc` and `hbc'` removed from `z1`: `vstepVJ` cannot decide the test, so `vrunVJ` stops at the statement and the next tactic fails: **errors in `z1` only**; their sites in the addendum. |
| SJ4 | Budget ≤ 4 logs. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## ADDENDUM 1 — the builds, SJ3's site (2026-12-05 11:31 PST, before the red is built)
- **bf-490** (`EXIT=1`, ONE error): `srcR_iteB` is `Brownfield.SRS`'s, unqualified in StepJ; qualified. So StepJ was NOT green at its first build (SJ1 false as worded).
- **bf-491** (`EXIT=0`, 0 errors, 0 `sorry`): StepJ GREEN (`letIteT_rule`, `srcR_pj` on the three axioms); the control GREEN: `z1_ctl` and `z1B_ctl` (the three axioms) close through `vrunVJ`/`vrunRSNJ` with no hand step.
- **The red** attempts/StepJCtlMutB.lean (the byte facts removed from z1_ctl): **SJ3's site: :36:25**, the second `rfl` of the `ite_cases` that now meets the unstepped statement (bf-474's shape), ONE error; derived from the file by this command.
