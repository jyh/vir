# PREDICTIONS — STATUS-vir row 735 stage 3: the HARDENED count evaluates in range

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree. Stages 0a–2
are scored (RESULTS-HARDENED-KJ-0 7/7, RESULTS-HARDENED-KJ-1 5/5). The red's site is fixed in a dated addendum before the red is
built. Template: row 734's stage 3 (PREDICTIONS-HARDENED-ZV-2, 3/5: its HS1 coin flip failed because `vrunRSN` had no step for the
poison statement; row 736's `vrunRSNJ` is that step, and its control re-proved the size function's z1B with no hand step).

## The objects (derived by tools/mk_cares_count_cvj_s3.py, committed with this pin)
`Brownfield/S2B/SrcKj.lean` and `SrcTypedKj.lean` from SrcKv and SrcTypedKv by ORDERED renames (`GreenCaresCountCvV` → `…CvJ`,
`tl_cares_count_mcv` → `…_mcvj`, `cares_count_cv_srcInRange` → `cares_count_cvj_srcInRange`, `SRCK` → `SRCKJ`, `KV` → `KJ`, `eTyK`
→ `eTyKj`, then `kv` → `kj` and `Kv` → `Kj`), one provenance line each, and by hand in SrcKj only: `import Brownfield.S2B.StepJ` and
every `vrunRSN` → `vrunRSNJ` (11). No other proof text changes; no byte premise enters (the poison test's results are Bools, which
`Atom.InR₂` does not constrain: RESULTS-HARDENED-ZV-2).

## Measured before the pin (a dry run in scratch; not predictions)
The tool's map-back check: SrcKj differs from SrcKv in 24 lines (the provenance line, the import, 11 lines × 2 for `vrunRSNJ`),
SrcTypedKj in 1 (the provenance line). tools/open_census.py `--dry`: 0 findings over the two files.

## Predictions
| id | prediction |
|---|---|
| HR1 | The two committed files are byte-equal to the dry run's. |
| HR2 | SrcKj and SrcTypedKj GREEN at their FIRST build: `cares_count_cvj_srcInRange` is the plain claim renamed (region length Ln ≤ 2⁶⁰, nothing else); `kj_srcInRange_typed` likewise; 0 `sorry`; every printed axiom set within [propext, Classical.choice, Quot.sound]. |
| HR3 | **The red** (attempts/SrcKjMutL.lean, audit): `hLn` weakened to `Ln ≤ 2 ^ 63` in `cares_count_cvj_srcInRange`'s statement only (row 734's HS4 form): **ONE error**, at the claim's use of `hLn`; the site in the addendum. |
| HR4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a block lemma that needs more than `vrunRSNJ` for a poison statement (then the StepJ control's reach was one program: a finding); a
byte premise needed for in-range evaluation; an axiom beyond the three.

## ADDENDUM 1 — the build, the red's site (2026-12-05 11:49 PST, before the red is built)
- **bf-498** (SrcKj, SrcTypedKj): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; 8 printed axiom sets,
  each [propext, Classical.choice, Quot.sound]. SrcKj's warnings are SrcKv's, but one moved: in k10R `vrunRSNJ` closes the final
  `ret` itself (its `srcR_ret` alternative), so the whole `all_goals first …` line after it now "does nothing" (in SrcKv only its
  second alternative did).
- **The red** attempts/SrcKjMutL.lean: line 172 with `2 ^ 60` → `2 ^ 63` (`diff`: that line only). **HR3's site: :174:31**, the
  `hLn` argument of `k0R` in the claim's proof; the column by the codepoint rule that reproduces HS4's measured :112:31 on
  SrcZjMutL. No prediction moves.
