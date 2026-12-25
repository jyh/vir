# PREDICTIONS — STATUS-vir row 738, the fixed writer's stage 4a: the HARDENED writer through x86

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree. Stages 0a–3
are scored (RESULTS-HARDENED-FJ-0..5, 27/27). Template: the count's stage 4a (PREDICTIONS-HARDENED-KJ-3, 3/3). The red's site is
fixed in a dated addendum before the red is built.

## The object (derived by tools/mk_cares_fixed_cvj_s4.py, committed with this pin)
`Brownfield/S2B/X86Fj.lean` from X86Fv by ORDERED renames (`cares_fixed_cv_value` → `cares_fixed_cvj_value`, `cares_fixed_x86_value`
→ `cares_fixed_x86j_value`, `FV.` → `FJ.`, `eTyE` → `eTyFj`, `Γe` → `Γfj`, then `fv` → `fj` and `Fv` → `Fj`), a provenance line, and
by hand: `hbyte` on `fj_noFaultPV` and `cares_fixed_x86j_value` (beside `hroom`), passed at its three uses (the L2 value triple,
`fj_noFaultPV`, `fj_value_typed`). Dry run: map-back diff 11 lines (provenance; five lines − and +); open census 0.

## Predictions
| id | prediction |
|---|---|
| HX1 | X86Fj committed byte-equal to the dry run, GREEN at its first build: `cares_fixed_x86j_value` = the plain `cares_fixed_x86_value`'s hypotheses + `hbyte`, the same conclusion shape; `fj_noFaultPV` and it on the three axioms; 0 `sorry`. |
| HX2 | **The red** (attempts/X86FjMutB.lean, audit): `hbyte` dropped from `fj_noFaultPV`'s application of `cares_fixed_cvj_value`: **ONE error** there (the site in the addendum). |
| HX3 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a G application that needs a premise `hbyte` does not supply; an axiom beyond the three.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:30 PST, before the red is built)
- **bf-519** (X86Fj): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; `fj_noFaultPV` and
  `cares_fixed_x86j_value` on [propext, Classical.choice, Quot.sound].
- **The red** attempts/X86FjMutB.lean: line 32 with `hbyte` dropped from `fj_noFaultPV`'s application (`diff`: that line only).
  **HX2's site: :32:103**, the argument `σ` standing where `hbyte` is expected, by the codepoint rule that reproduced HX2 (row 734),
  HQ2 and HU4. No prediction moves.
