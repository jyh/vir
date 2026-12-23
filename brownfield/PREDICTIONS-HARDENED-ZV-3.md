# PREDICTIONS — STATUS-vir row 734 stage 4a: the HARDENED size function through x86 (G at its instance)

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE the object exists. Stages 0a–3 are scored
(RESULTS-HARDENED-ZV-0, -1, -2). The red's site is fixed in a dated addendum before the red is built.

## The object
`Brownfield/S2B/X86Zj.lean` from X86Zv.lean by exact, asserted renames (`ZV.` → `ZJ.`, `cares_size_cv_value` →
`cares_size_cvj_value`, `cares_size_x86_value` → `cares_size_x86j_value`, `eTyZ` → `eTyJ`, `Γz` → `Γzj`, then `zv` → `zj`, `Zv` →
`Zj`), then by hand: `hbyte` added to `zj_noFaultPV` and `cares_size_x86j_value` and passed at their three uses
(`cares_size_cvj_value`, `zj_noFaultPV`, `zj_value_typed`).

## Predictions
| id | prediction |
|---|---|
| HX1 | X86Zj GREEN at its first build: `cares_size_x86j_value` = the plain `cares_size_x86_value`'s hypotheses + `hbyte`, the same conclusion shape (DONE with z + 2 as a word, or the resource exit); `zj_noFaultPV` and it on the three axioms; 0 `sorry`. |
| HX2 | **The red** (attempts/X86ZjMutB.lean, audit): `hbyte` dropped from `zj_noFaultPV`'s application of `cares_size_cvj_value`: **ONE error** there (the site in the addendum). |
| HX3 | Budget ≤ 3 logs. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a stage-4 premise the hardened term does not meet that the plain one did (a finding); an axiom beyond the three.

## ADDENDUM 1 — the green, HX2's site (2026-12-05 11:10 PST, before the red is built)
- **bf-484** (`EXIT=0` at the FIRST build, 0 errors, 0 `sorry`): `zj_noFaultPV` and `cares_size_x86j_value` on [propext,
  Classical.choice, Quot.sound].
- **The red** attempts/X86ZjMutB.lean: line 29 with `hbyte` dropped (`diff`: that line only). **HX2's site: :29:87**, the
  argument `σ` standing where `hbyte` is expected. No prediction moves.
