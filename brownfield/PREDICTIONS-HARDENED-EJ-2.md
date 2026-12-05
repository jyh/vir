# PREDICTIONS — STATUS-vir row 738, the 1.11.0 writer's stage 0e: its TIGHT value file (VT) over the HARDENED term

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree. Stages 0a–0d
are scored (RESULTS-HARDENED-EJ-0 6/6, EJ-1 4/4). Template: the fixed writer's VT (PREDICTIONS-HARDENED-FJ-3). The red's site is
fixed in a dated addendum before the red is built.

## The object (derived by tools/mk_cares_enc_cvj_vt.py, committed with this pin)
`Brownfield/GreenCaresEncCvJVT.lean` from GreenCaresEncCvVT (357 lines; the copy loop `c19T`, the label loop `o4T`, the entry `v0T`
and the claim `cares_p1_cv_value_tight`: the value under the domain `hlab` and the TIGHT room |(enc s).1| ≤ Lq) by ORDERED renames
(`GreenCaresEncCv` → `…CvJ`, `cares_p1_cv_` → `cares_p1_cvj_`, `EV` → `EJ`, `Ev` → `Ej`), `vrunVJ` for `vrunV` (22), `hbyte` on
`c19T`, `o4T`, `v0T` and the claim and passed at their calls, and 9 byte facts covering its 10 poison statements: c19T `name + p`
(blocks 19, 20, 22), `name + (p + 1)` (23), `name + p'` (25); o4T `name + m` (4, 5), `name + p''` (27); v0T `name + (0 + 0)` and
`name` (0), `name + (0 + 1)` and `name + 1` (1). Dry run: the renames touch only the intended tokens; `tools/open_census.py --dry`:
0 findings.

## Predictions
| id | prediction |
|---|---|
| HY1 | GreenCaresEncCvJVT committed byte-equal to the dry run, GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`); `o4T` and `cares_p1_cvj_value_tight` on the three axioms; the claim's statement is the plain one plus `hbyte` (names normalised). |
| HY2 | No hand step for any poison statement (`letIteT` 0 times). |
| HY3 | **The red** (attempts/GreenCaresEncCvJVTMutB.lean, audit): c19T's block-23 fact `hbp1` deleted: **exactly ONE error, in c19T at block 23**; the site in the addendum. |
| HY4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context where the stepper meets it; a fact in a form the stepper does not meet; an axiom beyond the
three; this file edited after the object exists, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:43 PST, before the red is built)
- **bf-525** (`saltbuild EXIT=0`): GREEN at the first build, 0 errors in both orders, 0 `sorry`; `o4T` and
  `cares_p1_cvj_value_tight` on [propext, Classical.choice, Quot.sound].
- **The red** attempts/GreenCaresEncCvJVTMutB.lean: c19T's block-23 `have hbp1 …` deleted by `awk` (the line after the "block 23
  reads" comment; `diff`: line 80 of the green only). **HY3's site: :81:31**, the second `rfl` of the `ite_cases` after `refine
  goEj 23 …; vrunVJ`, derived by codepoint column from the file (SJ3's rule). No prediction moves.
