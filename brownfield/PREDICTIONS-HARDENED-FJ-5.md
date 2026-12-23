# PREDICTIONS — STATUS-vir row 738, the fixed writer's stage 3: the HARDENED writer evaluates in range

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree. Stages 0a–2
are scored (RESULTS-HARDENED-FJ-0..4, 23/23). Template: the count's stage 3 (PREDICTIONS-HARDENED-KJ-2, 4/4). The red's site is
fixed in a dated addendum before the red is built.

## The objects (derived by tools/mk_cares_fixed_cvj_s3.py, committed with this pin)
`Brownfield/S2B/SrcFj.lean` and `SrcTypedFj.lean` from SrcFv (466 lines) and SrcTypedFv by ORDERED renames (`GreenCaresFixedCv` →
`…CvJ`, `tl_cares_encode_fixed_mcv` → `…_mcvj`, `cares_fixed_cv_` → `cares_fixed_cvj_`, `SRCE` → `SRCFJ`, `FV` → `FJ`, `eTyE` →
`eTyFj`, then `fv` → `fj` and `Fv` → `Fj`; a comment's name of the real file SrcFvProbe.lean restored), a provenance line each, and
in SrcFj `import Brownfield.S2B.StepJ` and `vrunRSNJ` for `vrunRSN` (33). No byte premise enters (RESULTS-HARDENED-KJ-2).
Dry run: map-back diffs SrcFj 68 lines (provenance, import, 33 × 2), SrcTypedFj 1; open census 0.

## Predictions
| id | prediction |
|---|---|
| HW1 | The two committed files byte-equal to the dry run. |
| HW2 | SrcFj and SrcTypedFj GREEN at their FIRST build: `cares_fixed_cvj_srcInRange` is the plain claim renamed (region length Ln ≤ 2⁶⁰, nothing else), `fj_srcInRange_typed` likewise; 0 `sorry`; every printed axiom set within the three. |
| HW3 | **The red** (attempts/SrcFjMutL.lean, audit): `hLn` weakened to `Ln ≤ 2 ^ 63` in `cares_fixed_cvj_srcInRange`'s statement only: **ONE error**, at the claim's use of `hLn` (`f0R`'s argument); the site in the addendum. |
| HW4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a block lemma that needs more than `vrunRSNJ` for a poison statement (the writer's 33-block term reaches shapes the count's did
not); a byte premise needed in range; an axiom beyond the three.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:28 PST, before the red is built)
- **bf-517** (SrcFj, SrcTypedFj): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; 12 printed axiom sets,
  each [propext, Classical.choice, Quot.sound]; SrcFj took 84 s. Its warnings are linter notes (unused section variables, unused
  names, one never-executed tactic, one `all_goals` that does nothing, as in the count's SrcKj).
- **The red** attempts/SrcFjMutL.lean: line 452 with `2 ^ 60` → `2 ^ 63` (`diff`: that line only). **HW3's site: :454:34**, the
  `hLn` argument of `f0R` in the claim's proof, by the codepoint rule that reproduced HS4 and HR3. No prediction moves.
