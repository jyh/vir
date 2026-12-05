# PREDICTIONS — STATUS-vir row 738, the fixed writer's stages 1 + 2: typed, statics, and both value claims on the typed instance

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree. The fixed
writer's stage 0 is scored whole (RESULTS-HARDENED-FJ-0..3, 18/18). Template: the count's stages 1 + 2 (PREDICTIONS-HARDENED-KJ-1,
5/5). The red's site is fixed in a dated addendum before the red is built.

## The objects (derived by tools/mk_cares_fixed_cvj_s12.py, committed with this pin)
`Brownfield/S2B/TypedFj.lean`, `StaticsFj.lean`, `EnvFj.lean`, `TransferFj.lean` from TypedFv, StaticsFv, EnvFv, TransferFv by ORDERED
renames (`GreenCaresFixedCv` → `…CvJ`, the probe's module, `tl_cares_encode_fixed_mcv` → `…_mcvj`, `cares_fixed_cv_` →
`cares_fixed_cvj_`, `FV.` → `FJ.`, `eTyE` → `eTyFj`, `Γe` → `Γfj`, `ctlE_` → `ctlFj_`, `ownE_` → `ownFj_`, `lift_tyE` → `lift_tyFj`,
then `fv` → `fj` and `Fv` → `Fj`), a provenance line each, and by hand: FT3's docstring counts the hardened term's loads (37);
`fj_value_typed` and `fj_value_typed_tight` take `hbyte` and pass it to `cares_fixed_cvj_value{,_tight}`.

## Measured before the pin (a dry run; not predictions)
The tool's token-exact map-back: TypedFj differs from its source in 3 lines (provenance, the docstring as − and +), StaticsFj and
EnvFj in 1, TransferFj in 9 (provenance; two binders and two applications, − and + each). Open census `--dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| HU1 | The four committed files are byte-equal to the dry run. |
| HU2 | TypedFj GREEN: `fj_typedB` (the checker's decision on the HARDENED writer, not measured before) and the controls as for the plain writer: `ctlFj_untyped` false, `ctlFj_pair` false, `ctlFj_nostore` FALSE (the writer stores, so crc32's store-refusing checker refuses it), `ownFj_untracked` true; `lift_tyFj` by `rfl`. |
| HU3 | StaticsFj, EnvFj, TransferFj GREEN at the first build that compiles them; `fj_value_typed` and `fj_value_typed_tight` have the plain theorems' hypotheses plus `hbyte`; every printed axiom set within the three; 0 `sorry`. |
| HU4 | **The red** (attempts/TransferFjMutB.lean, audit): `hbyte` dropped from `fj_value_typed`'s application of `cares_fixed_cvj_value`: **ONE error** there; the site in the addendum. |
| HU5 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
the checker refusing the hardened writer (a poison statement S2-B cannot type beside a store); a stage-1/2 proof that does not
survive the renames; an axiom beyond the three.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:25 PST, before the red is built)
- **bf-515** (the four files): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; 19 printed axiom sets
  (counted by `grep`), 16 on [propext] (`fj_typedB` and every control among them) and 3 (`fj_compile_noovf`, `fj_value_typed`,
  `fj_value_typed_tight`) on [propext, Classical.choice, Quot.sound].
- **The red** attempts/TransferFjMutB.lean: line 49 with `hbyte` dropped from `fj_value_typed`'s application (`diff`: that line
  only). **HU4's site: :49:99**, the argument `σ` standing where `hbyte` is expected, by the codepoint rule that reproduces HY4's
  and HJ4's measured sites. No prediction moves.
