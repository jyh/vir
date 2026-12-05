# PREDICTIONS — STATUS-vir row 738, the fixed writer's stage 0c: its first VALUE file (V1) over the HARDENED term

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the object below exists in the tree. Stage 0a/0b
(the safety file) is scored (RESULTS-HARDENED-FJ-0, 6/6). PRICE-HARDENED-WRITERS ADDENDUM 1 found the three value files the price
missed; this pin takes the first. The red's site is fixed in a dated addendum before the red is built.

## The object (derived by tools/mk_cares_fixed_cvj_v1.py, committed with this pin)
`Brownfield/GreenCaresFixedCvJV1.lean` from GreenCaresFixedCvV1 (213 lines; `c8V`, the count loop, and `c19V`, the copy loop, on the
value triple) by ORDERED renames (`GreenCaresFixedCv` → `…CvJ`, `FV` → `FJ`, `Fv` → `Fj`), `vrunVJ` for `vrunV` (18), `hbyte` on
`c8V` and `c19V`, and 5 byte facts covering its 9 reads: c8V `name + p` (blocks 8, 9, 11), `name + (p + 1)` (12); c19V `name + p`
(19, 20, 22), `name + (p + 1)` (23), `name + p'` (25). Dry run: the renames touch only the intended tokens; open census 0.

## Predictions
| id | prediction |
|---|---|
| HG1 | GreenCaresFixedCvJV1 committed byte-equal to the dry run, GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`); `c8V` and `c19V` on the three axioms; each statement is the plain one plus `hbyte` (names normalised). |
| HG2 | No hand step for any poison statement: `letIteT` appears 0 times; `vrunVJ` steps the 9 statements. |
| HG3 | **The red** (attempts/GreenCaresFixedCvJV1MutB.lean, audit): c8V's block-12 fact `hbp1` deleted: **exactly ONE error, in c8V at block 12**; the site in the addendum. |
| HG4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a value-side read whose bound is not in context (the price's named risk); an axiom beyond the three; this file edited after the
object exists, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:19 PST, before the red is built)
- **bf-509** (`saltbuild EXIT=0`): GREEN at the first build, 0 errors in both orders, 0 `sorry`; `c8V` and `c19V` on [propext,
  Classical.choice, Quot.sound].
- **The red** attempts/GreenCaresFixedCvJV1MutB.lean: c8V's block-12 `have hbp1 …` deleted by `awk` (`diff`: line 74 of the
  green only; c19V's `hbp1` untouched). **HG3's site: :75:31**, the second `rfl` of the `ite_cases` after `refine goFj 12 …;
  vrunVJ`, derived by codepoint column from the file (SJ3's rule). No prediction moves.
