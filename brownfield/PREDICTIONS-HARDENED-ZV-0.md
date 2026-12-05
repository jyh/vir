# PREDICTIONS — STATUS-vir row 734 stages 0a + 0b: the HARDENED cares_size_fixed term and its VALUE triple

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE any of the objects below exists and before
any Lean for them. PRICE-HARDENED-CHAIN prices the chain (9–16 logs; this pin covers 0a + 0b, 3–6 of them). The red's site is
fixed in a dated addendum after the objects are written and before the red is built; the predictions here do not move.

## The objects
- **0a** `Brownfield/TL_cares_size_fixed_mcvj.lean`, printed by T (tools/llvm2s1.py at a1f3aba or later, unchanged since) with
  row 722's flags plus `--poison-join` and `--name tl_cares_size_fixed_mcvj`; `Brownfield/CaresSizeCvjProbe.lean`,
  CaresSizeCvProbe.lean under exact renames (`mcv` → `mcvj`, `ZV` → `ZJ`, `eZv` → `eZj`, `_zv` → `_zj`).
- **0b** `Brownfield/GreenCaresSizeCvJ.lean`: GreenCaresSizeCvV.lean under exact renames (`Zv` → `Zj`, `ZV` → `ZJ`, `zv_` →
  `zj_`, `mcv` → `mcvj`, `eZv` → `eZj`, `cares_size_cv_value` → `cares_size_cvj_value`), then by hand: the byte premise
  `hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255` added to `z1` and to the claim, and ONE step in
  `z1` after the load for the poison statement (its else branch closed by `hbyte` at c); the closed example at `\.` gets `hbyte`
  by `decide`.

## Predictions
| id | prediction |
|---|---|
| HZ1 | The TL file differs from TL_cares_size_fixed_mcv.lean only in the names and in ONE line (the dispatcher body), which carries 0 `FAULT` constants and exactly one load at −1 (bf-472's probe term, printed again). |
| HZ2 | CaresSizeCvjProbe GREEN at its first build: `wf_zj`, `fn_zj`, `ok2_zj` and the control `wf_zj_short` (wfB 0 is false), each by `decide +kernel`, within [propext, Classical.choice, Quot.sound]. |
| HZ3 | GreenCaresSizeCvJ GREEN: `cares_size_cvj_value` has exactly the plain claim's hypotheses plus `hbyte`, and its axioms are the three; 0 `sorry`. |
| HZ4 | The closed example at `\.` (the census witness) elaborates with `hbyte` proved by `decide`: the premise holds at a real input. |
| HZ5 | **The red** (attempts/GreenCaresSizeCvJMutB.lean, audit mode): the file with `hbyte`'s USE in `z1`'s new step removed (the else branch left to close without it): **exactly ONE error, at that step**; the site in the addendum. |
| HZ6 | Budget ≤ 6 logs at P2. No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a hardened term that differs from the plain one anywhere but the poison statement and the names; a value proof that needs the
zero fill in a way `hbyte` does not replace (then the price's 0b band is low: post the wall); a premise no real input satisfies;
an axiom beyond the three; this file edited after the objects exist, except the dated addendum.

## ADDENDUM 1 — the builds so far, the red's site (2026-12-05 10:59 PST, before the red is built)
- **bf-473** (`saltbuild EXIT=1`, 5 errors, one cause): the probe's import kept the PLAIN TL module: the rename matched
  `tl_cares_size_fixed_mcv`, and the import line spells it `TL_` (capital). Fixed by hand (the import line only).
- **bf-474** (`EXIT=1`, ONE error :83:25): stage 0a GREEN in the same build (`wf_zj`, `fn_zj`, `ok2_zj`, `wf_zj_short`, each on
  [propext]). `vstepV` has no rule for a `letE` whose head is an `ite`, so z1's `ite_cases` met the poison statement. Fixed
  by `letIteT_rule` (8 lines: `letE_rule`, `ite_true_rule`, `ret_rule'`) and one `refine` with the byte facts.
- **bf-475** (`EXIT=0`, 0 errors, 0 `sorry`): `cares_size_cvj_value` on [propext, Classical.choice, Quot.sound]; the linter
  names the simp facts used: `hbc.1`, `hbc.2` (the `fn (name + c)` form).
- **The red** attempts/GreenCaresSizeCvJMutB.lean: the file with that one simp's byte facts removed (`diff`: line 93 only).
  **HZ5's site: :93:29**, the `by` whose simp can no longer close `toBool … = some true` (unsolved goals). No prediction
  above moves.
