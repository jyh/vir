# PREDICTIONS — STATUS-vir row 738, the fixed writer's stage 0e: VT (the TIGHT value claim) over the HARDENED term

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree. Stages 0a–0d
are scored (RESULTS-HARDENED-FJ-0..2). The red's site is fixed in a dated addendum before the red is built.

## The object (derived by tools/mk_cares_fixed_cvj_vt.py, committed with this pin)
`Brownfield/GreenCaresFixedCvJVT.lean` from GreenCaresFixedCvVT (351 lines: `c19T`, `v16T`, `o4T`, `v0T` and the TIGHT value claim
`cares_fixed_cv_value_tight`, which TransferFv also carries) by ORDERED renames (`GreenCaresFixedCv` → `…CvJ`, `cares_fixed_cv_` →
`cares_fixed_cvj_`, `FV` → `FJ`, `Fv` → `Fj`), `vrunVJ` for `vrunV` (22), `hbyte` on `c19T`, `o4T`, `v0T` and the claim, passed to
`c8V`, `c19T`, `o4T` and `v0T`, and 9 byte facts: c19T `name + p` (19, 20, 22), `name + (p + 1)` (23), `name + p'` (25); o4T
`name + m` (4, 5), `name + p''` (27); v0T block 0 and block 1, both forms each. Dry run: renames as intended; open census 0.

## Predictions
| id | prediction |
|---|---|
| HT1 | GreenCaresFixedCvJVT committed byte-equal to the dry run, GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`); `o4T` and `cares_fixed_cvj_value_tight` on the three axioms; the claim is the plain one plus `hbyte` (names normalised). |
| HT2 | No hand step for any poison statement (`letIteT` 0 times). |
| HT3 | **The red** (attempts/GreenCaresFixedCvJVTMutB.lean, audit): c19T's block-23 fact `hbp1` deleted: **exactly ONE error, in c19T at block 23**; the site in the addendum. |
| HT4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context; an axiom beyond the three; this file edited after the object exists, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:22 PST, before the red is built)
- **bf-513** (`saltbuild EXIT=0`): GREEN at the first build, 0 errors in both orders, 0 `sorry`; `o4T` and
  `cares_fixed_cvj_value_tight` on [propext, Classical.choice, Quot.sound].
- **The red** attempts/GreenCaresFixedCvJVTMutB.lean: c19T's block-23 `have hbp1 …` deleted by `awk` (`diff`: line 78 of the green
  only). **HT3's site: :79:31**, the second `rfl` of the `ite_cases` after `refine goFj 23 …; vrunVJ`, derived by codepoint column
  from the file (SJ3's rule). No prediction moves.
