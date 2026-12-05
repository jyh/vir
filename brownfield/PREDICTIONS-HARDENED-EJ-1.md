# PREDICTIONS — STATUS-vir row 738, the 1.11.0 writer's stage 0d: its second VALUE file (V2) and the value claim over the HARDENED term

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree. Stages 0a–0c
are scored (RESULTS-HARDENED-EJ-0, 6/6). Template: the fixed writer's V2 (PREDICTIONS-HARDENED-FJ-2, 4/4). The red's site is fixed
in a dated addendum before the red is built.

## The object (derived by tools/mk_cares_enc_cvj_v2.py, committed with this pin)
`Brownfield/GreenCaresEncCvJV2.lean` from GreenCaresEncCvV2 (287 lines; the label loop `o4V`, the entry `v0V` and the claim
`cares_p1_cv_value`, c-ares 1.11.0's VALUE under its DOMAIN premise `hlab : labsLt (2 ^ 31) …`) by ORDERED renames
(`GreenCaresEncCv` → `…CvJ`, `cares_p1_cv_` → `cares_p1_cvj_`, `EV` → `EJ`, `Ev` → `Ej`), `vrunVJ` for `vrunV` (19), `hbyte` on
`o4V`, `v0V` and the claim and passed at their four calls (o4V's of c8V and c19V, v0V's of o4V, the claim's of v0V), and 6 byte
facts covering its 5 reads: o4V `name + m` (blocks 4, 5), `name + p''` (27); v0V `name + (0 + 0)` and `name` (0), `name + (0 + 1)`
and `name + 1` (1). The anchors are the 1.11.0 file's own (the fixed writer's `hz64` is `hlab` here; `ln` is BitVec 32). Dry run:
the renames touch only the intended tokens; `tools/open_census.py --dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| HV1 | GreenCaresEncCvJV2 committed byte-equal to the dry run, GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`); `o4V` and `cares_p1_cvj_value` on the three axioms; the claim's statement is the plain one plus `hbyte` (names normalised). |
| HV2 | No hand step for any poison statement (`letIteT` 0 times). |
| HV3 | **The red** (attempts/GreenCaresEncCvJV2MutB.lean, audit): o4V's block-27 fact `hbp''` deleted: **exactly ONE error, in o4V at block 27**; the site in the addendum. |
| HV4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context where the stepper meets it; a fact in a form the stepper does not meet (block 0 or 1); an axiom
beyond the three; this file edited after the object exists, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:41 PST, before the red is built)
- **bf-523** (`saltbuild EXIT=0`): GREEN at the first build, 0 errors in both orders, 0 `sorry`; `o4V` and `cares_p1_cvj_value` on
  [propext, Classical.choice, Quot.sound].
- **The red** attempts/GreenCaresEncCvJV2MutB.lean: o4V's block-27 `have hbp'' …` deleted by `awk` (the line after the "block 27
  reads" comment; `diff`: line 156 of the green only). **HV3's site: :158:31**, the second `rfl` of the `ite_cases` after `refine
  goEj 27 …; vrunVJ`, derived by codepoint column from the file (SJ3's rule). No prediction moves.
