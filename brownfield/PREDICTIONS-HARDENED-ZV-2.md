# PREDICTIONS — STATUS-vir row 734 stage 3: the HARDENED term evaluates in range (SrcInRange)

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE the objects exist. Stages 0a–2 are scored
(RESULTS-HARDENED-ZV-0, -1). Any red's site is fixed in a dated addendum before that red is built.

## The objects
`Brownfield/S2B/SrcZj.lean` and `SrcTypedZj.lean`, derived from row 722's SrcZv and SrcTypedZv by exact, asserted renames
(`GreenCaresSizeCvV` → `GreenCaresSizeCvJ`, `tl_cares_size_fixed_mcv` → `…_mcvj`, `Brownfield.ZV` → `Brownfield.ZJ`,
`SRCZ.` / `Brownfield.SRCZ` → `…SRCZJ…`, `cares_size_cv_srcInRange` → `cares_size_cvj_srcInRange`, `eTyZ` → `eTyJ`, then `zv` →
`zj` and `Zv` → `Zj`). SrcZv's claim assumes NO cell value, and its stepper `vrunRSN` explores both arms of a test.

## Predictions
| id | prediction |
|---|---|
| HS1 | **My estimate, stated as a coin flip:** `vrunRSN` steps the poison statement in block 1 (`letE (ite …) rest`, both arms: the then arm returns 0, the else arm's load at −1 has no successor), so SrcZj is GREEN at its FIRST build with NO hand edit and no byte premise (its claim stays "no cell value assumed"). If it is red, the red is in `z1B` only, and the fix is a step for the statement, not a premise. |
| HS2 | SrcTypedZj GREEN once SrcZj is: `zj_srcInRange_typed`, the plain statement with names renamed. |
| HS3 | Every printed axiom set within the three; 0 `sorry`. |
| HS4 | **The red** (after the green; attempts/SrcZjMutL.lean, audit): `hLn` weakened to `Ln ≤ 2 ^ 63` in `cares_size_cvj_srcInRange` only, so the in-range bound on c no longer follows: the site in the addendum, written after the green and before the red. |
| HS5 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a red outside `z1B` (the poison statement is not the only change the stepper meets); a fix that needs the byte premise here (then
the claim would assume cell values, which the plain one does not: a finding to state); an axiom beyond the three.
