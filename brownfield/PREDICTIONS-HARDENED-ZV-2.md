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

## ADDENDUM 1 — HS1 measured red, the fix's scope (2026-12-05 11:08 PST, before the fix is built)
- **bf-479** (`saltbuild EXIT=1`, 3 errors, all in `z1B` :75; `z3R`, `z2R` green): HS1's coin flip came out red, and its
  fallback holds (z1B only). **bf-480** (attempts/SrcZjDiag.lean, `EXIT=0`): after `vrunRSN` ONE goal is left, `SrcInRange (letE
  tunit (ite (0 ≤ x ∧ x ≤ 255) (ret 0) (letE (ret k) (load [var 0, −1]; ret 0))) rest, σ)` with x an arbitrary Int.
  `vstepRSN` has no rule for a `letE` whose head is not a `ret`.
- **No premise is needed:** `Atom.InR₂` constrains only Int RESULTS of prims; the test's results are Bools. The fix is a new
  GENERIC file Brownfield/S2B/SrcRJ.lean (`srcR_letE` over `steps₂_letE`; `pj_head_ret`: the head returns only 0, on its
  store, because `Store.load` at −1 has no value) and one step in z1B (`srcR_letE` + `srcR_iteB`; the rest as before). The
  claim stays "no cell value assumed". This is more than the price's "one step": a new generic file. **Budget: HS5's 4 will be
  exceeded by at least 1 (fix build + red); stated here before the build.** HS4's red site follows the green.

## ADDENDUM 2 — the fix green, HS4's site (2026-12-05 11:09 PST, before the red is built)
- **bf-481** (`EXIT=1`, ONE error): my helper `evalL_two_const`'s simp left a `match`; rewritten as a case split.
- **bf-482** (`EXIT=0`, 0 errors, 0 `sorry`): SrcRJ, SrcZj, SrcTypedZj GREEN; 9 printed axiom sets, all [propext,
  Classical.choice, Quot.sound]. `cares_size_cvj_srcInRange` keeps the plain claim's hypotheses: NO cell value assumed.
- **The red** attempts/SrcZjMutL.lean: `hLn` weakened to `Ln ≤ 2 ^ 63` in `cares_size_cvj_srcInRange` only (`diff`: line 110).
  **HS4's site: :112:31**, the `hLn` argument to `z0R`, which needs `Ln ≤ 2 ^ 60`. No prediction moves.
