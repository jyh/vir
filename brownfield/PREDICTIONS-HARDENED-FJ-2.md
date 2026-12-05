# PREDICTIONS — STATUS-vir row 738, the fixed writer's stage 0d: V2 (the VALUE claim) over the HARDENED term

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree. Stages 0a–0c
are scored (RESULTS-HARDENED-FJ-0 6/6, FJ-1 4/4). The red's site is fixed in a dated addendum before the red is built.

## The object (derived by tools/mk_cares_fixed_cvj_v2.py, committed with this pin)
`Brownfield/GreenCaresFixedCvJV2.lean` from GreenCaresFixedCvV2 (282 lines: the outer loop `o4V`, `v0V`, and the writer's VALUE claim
`cares_fixed_cv_value`, which stage 2 transfers) by ORDERED renames (`GreenCaresFixedCv` → `…CvJ`, `cares_fixed_cv_value` →
`cares_fixed_cvj_value`, `FV` → `FJ`, `Fv` → `Fj`), `vrunVJ` for `vrunV` (19), `hbyte` on `o4V`, `v0V` and the claim, passed to
`c8V`, `c19V`, `o4V` and `v0V` (one call each), and 6 byte facts: o4V `name + m` (blocks 4, 5), `name + p''` (27); v0V `name +
(0 + 0)` AND `name` (0), `name + (0 + 1)` AND `name + 1` (1). Dry run: renames as intended; open census 0.

## Predictions
| id | prediction |
|---|---|
| HH1 | GreenCaresFixedCvJV2 committed byte-equal to the dry run, GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`); `o4V` and `cares_fixed_cvj_value` on the three axioms; the claim's statement is the plain one plus `hbyte` (names normalised). |
| HH2 | No hand step for any poison statement (`letIteT` 0 times). |
| HH3 | **The red** (attempts/GreenCaresFixedCvJV2MutB.lean, audit): o4V's block-27 fact `hbp''` deleted: **exactly ONE error, in o4V at block 27**; the site in the addendum. |
| HH4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context; a call whose `hbyte` the callee does not take where it is passed (an elaboration error in the
derivation, not the term); an axiom beyond the three; this file edited after the object exists, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:21 PST, before the red is built)
- **bf-511** (`saltbuild EXIT=0`): GREEN at the first build, 0 errors in both orders, 0 `sorry`; `o4V` and `cares_fixed_cvj_value`
  on [propext, Classical.choice, Quot.sound].
- **The red** attempts/GreenCaresFixedCvJV2MutB.lean: o4V's block-27 `have hbp'' …` deleted by `awk` (`diff`: line 154 of the
  green only). **HH3's site: :156:31**, the second `rfl` of the `ite_cases` after `refine goFj 27 …; vrunVJ`, derived by codepoint
  column from the file (SJ3's rule). No prediction moves.
