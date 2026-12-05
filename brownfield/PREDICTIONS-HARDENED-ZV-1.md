# PREDICTIONS — STATUS-vir row 734 stages 1 + 2: the HARDENED term typed, its statics, its value on the typed instance

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE any of the objects below exists. Stages 0a +
0b are scored (RESULTS-HARDENED-ZV-0, bceb54e). The red's site is fixed in a dated addendum before the red is built.

## The objects (derived from row 722's files by exact, asserted renames; ONE hand edit)
`Brownfield/S2B/TypedZj.lean`, `StaticsZj.lean`, `EnvZj.lean`, `TransferZj.lean` from TypedZv, StaticsZv, EnvZv, TransferZv,
renaming the module and declaration names (`GreenCaresSizeCvV` → `GreenCaresSizeCvJ`, `CaresSizeCvProbe` → `CaresSizeCvjProbe`,
`tl_cares_size_fixed_mcv` → `…_mcvj`, `cares_size_cv_value` → `cares_size_cvj_value`, `ZV.` → `ZJ.`, `eTyZ` → `eTyJ`, `Γz` →
`Γzj`, `ctlZ_` → `ctlZj_`, `ownZ_` → `ownZj_`, `lift_tyZ` → `lift_tyZj`, then `zv` → `zj` and `Zv` → `Zj`). The hand edit:
`zj_value_typed` takes `hbyte` and passes it to `cares_size_cvj_value`.

## Predictions
| id | prediction |
|---|---|
| HY1 | The renames fire as asserted; `diff` of each derived file against its source, names normalised back, shows only the `hbyte` lines in TransferZj. |
| HY2 | TypedZj GREEN: `zj_typedB` (the checker's decision, measured TRUE on this term in row 730's PJ5), and its controls as in row 722: `ctlZj_untyped` false, `ctlZj_pair` false, `ctlZj_nostore` true, `ownZj_untracked` true. |
| HY3 | StaticsZj, EnvZj, TransferZj GREEN; `zj_value_typed` has `zv_value_typed`'s hypotheses plus `hbyte`; every printed `#print axioms` within the three; 0 `sorry`. |
| HY4 | **The red** (attempts/TransferZjMutB.lean, audit): `hbyte` dropped from `zj_value_typed`'s application of `cares_size_cvj_value` (an argument missing): **ONE error** there; the site in the addendum. |
| HY5 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a stage-1 or stage-2 proof that does not survive the renames (then it depended on the plain term's shape: a finding); the
checker's TRUE not reproduced at the library level; an axiom beyond the three.
