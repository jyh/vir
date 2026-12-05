# PREDICTIONS — STATUS-vir row 735 stages 1 + 2: the HARDENED count typed, its statics, its value on the typed instance

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE any of the objects below exists in the tree.
Stages 0a + 0b are scored (RESULTS-HARDENED-KJ-0, cabb9b1, 7 of 7). The red's site is fixed in a dated addendum before the red
is built. Template: row 734's stages 1 + 2 (PREDICTIONS-HARDENED-ZV-1, 4 of 5, HY1 false for an unlisted provenance line).

## The objects (derived by tools/mk_cares_count_cvj_s12.py, committed with this pin)
`Brownfield/S2B/TypedKj.lean`, `StaticsKj.lean`, `EnvKj.lean`, `TransferKj.lean` from TypedKv, StaticsKv, EnvKv, TransferKv, by
ORDERED renames (`GreenCaresCountCvV` → `…CvJ`, `CaresCountCvProbe` → `CaresCountCvjProbe`, `tl_cares_count_mcv` → `…_mcvj`,
`cares_count_cv_value` → `cares_count_cvj_value`, `KV.` → `KJ.`, `eTyK` → `eTyKj`, `Γk` → `Γkj`, `ctlK_` → `ctlKj_`, `ownK_` →
`ownKj_`, `lift_tyK` → `lift_tyKj`, then `kv` → `kj` and `Kv` → `Kj`), one provenance line per file, and by hand: KT3's docstring
counts the hardened term's loads (twelve, not seven); `kj_value_typed` takes `hbyte` (its docstring says so) and passes it to
`cares_count_cvj_value`. The tool's own check maps every derived token back through an injective per-token inverse and prints the
lines that still differ from the source.

## Measured before the pin (a dry run in scratch; not predictions)
The tool's check: TypedKj differs from its source in 4 lines (the provenance line, KT3's docstring as 1 − 2 +), StaticsKj and EnvKj
in 1 (the provenance line), TransferKj in 6 (the provenance line, the docstring, the `hbyte` binder, the application). No plain
name survives (the tool asserts it). tools/open_census.py `--dry`: 0 findings over the four files.

## Predictions
| id | prediction |
|---|---|
| HJ1 | The committed four files are byte-equal to the dry run's (so HJ1 is the dry check above, reproduced in the tree). |
| HJ2 | TypedKj GREEN: `kj_typedB` (the checker's decision on the HARDENED count, not measured before: row 730's PJ5 and row 734's HY2 decided the size function's term), and the controls as for the plain count: `ctlKj_untyped` false, `ctlKj_pair` false, `ctlKj_nostore` true (the hardened count still has no store), `ownKj_untracked` true; `lift_tyKj` by `rfl`. |
| HJ3 | StaticsKj, EnvKj, TransferKj GREEN at the FIRST build that compiles them; `kj_value_typed` has `kv_value_typed`'s hypotheses plus `hbyte`; every printed `#print axioms` within [propext, Classical.choice, Quot.sound]; 0 `sorry`. |
| HJ4 | **The red** (attempts/TransferKjMutB.lean, audit): `hbyte` dropped from `kj_value_typed`'s application of `cares_count_cvj_value` (an argument missing): **ONE error** there; the site in the addendum. |
| HJ5 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a stage-1 or stage-2 proof that does not survive the renames (then it depended on the plain term's shape: a finding); the checker
refusing the hardened count (a poison statement S2-B cannot type in this program); an axiom beyond the three.

## ADDENDUM 1 — the build, the red's site (2026-12-05 11:46 PST, before the red is built)
- **bf-496** (TypedKj, StaticsKj, EnvKj, TransferKj): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`;
  18 printed axiom sets for the four files (counted by `grep` over the log), 16 on [propext] and 2 (`kj_compile_noovf`,
  `kj_value_typed`) on [propext, Classical.choice, Quot.sound]. `kj_typedB` is the checker's TRUE. StaticsKj
  carries the plain StaticsKv's one linter warning (`<;>` in `kj_good`).
- **The red** attempts/TransferKjMutB.lean: line 46 with `hbyte` dropped from the application (`diff`: that line only). **HJ4's
  site: :46:82**, the argument `σ` now standing where `hbyte` is expected; the column by a codepoint rule that reproduces HY4's
  measured :45:83 on TransferZjMutB. No prediction moves.
