# PREDICTIONS — STATUS-vir row 738, the 1.11.0 writer's stage 3: in-range evaluation of the HARDENED term, and its typed transfer

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree. Stages 0–2
are scored (RESULTS-HARDENED-EJ-0..3, 19/19). Template: the fixed writer's stage 3 (PREDICTIONS-HARDENED-FJ-5). The red's site is
fixed in a dated addendum before the red is built.

## The objects (derived by tools/mk_cares_enc_cvj_s3.py, committed with this pin)
`Brownfield/S2B/SrcEj.lean` from SrcEv (466 lines: the 33 blocks' in-range lemmas f0R..f32R and the claim
`cares_p1_cv_srcInRange`, region length Ln ≤ 2⁶⁰ and nothing else) and `SrcTypedEj.lean` from SrcTypedEv, by ORDERED renames by
name (the namespace SRCW → SRCWJ, free in the tree; `FatEv`, `eEv`, `ev_chain`, `ev_default`, `Brownfield.EV`, the Green module,
the TL body, `cares_p1_cv_` → `cares_p1_cvj_`, the module names, `eTyW` → `eTyWj`, `wv` → `wj`; never a bare `EV`, since SrcEv's
prose says EVERY), `import Brownfield.S2B.StepJ` and `vrunRSNJ` for `vrunRSN` (33). The tool's self-check: 68 changed lines after
mapping the names back (the provenance line, the import, 33 stepper lines each way) in SrcEj and the provenance line alone in
SrcTypedEj. `tools/open_census.py --dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| HZ1 | The two committed files byte-equal to the dry run. |
| HZ2 | SrcEj and SrcTypedEj GREEN at their FIRST build: `cares_p1_cvj_srcInRange` is the plain claim renamed (region length Ln ≤ 2⁶⁰, nothing else; no `hbyte`), `wj_srcInRange_typed` likewise; 0 `sorry`; every printed axiom set within the three. |
| HZ3 | **The red** (attempts/SrcEjMutL.lean, audit): `hLn` weakened to `Ln ≤ 2 ^ 63` in `cares_p1_cvj_srcInRange`'s statement only: **ONE error**, at the claim's use of `hLn` (`f0R`'s argument); the site in the addendum. |
| HZ4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a poison statement `vrunRSNJ` does not step (a hand step); a claim needing more than the plain one's premise; an axiom beyond the
three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:49 PST, before the red is built)
- **bf-529** (SrcEj, SrcTypedEj): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; 12 printed axiom sets
  for the two files' declarations, each [propext, Classical.choice, Quot.sound].
- **The red** attempts/SrcEjMutL.lean: line 452 with `2 ^ 60` → `2 ^ 63` (`diff`: that line only). **HZ3's site: :454:34**, the
  `hLn` argument of `f0R` in the claim's proof, by codepoint column from the file (the fixed writer's measured site, same line and
  column). No prediction moves.
