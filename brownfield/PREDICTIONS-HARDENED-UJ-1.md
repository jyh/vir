# PREDICTIONS — STATUS-vir row 745, D6's stages 1 + 2: typed, statics, env, and the value on the typed instance (HARDENED)

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. After RESULTS-HARDENED-UJ-0 (8/8). Template: row 738's fixed-writer stages 1 + 2 (PREDICTIONS-HARDENED-FJ-4,
5/5). The red's site is fixed in a dated addendum after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
tools/mk_unesc_d6_cvj_s12.py (committed with this pin) into scratch: every rename prints the tokens it touches; no plain name
survives (asserted); its self-check maps every token back through an injective inverse and finds, per file, the one provenance
line and (TransferUj only) the two `hbyte` lines, nothing else. tools/open_census.py over the four dry files: 0 findings. The new
names `Γuj`, `eTyUj`, `uj_typedB`, `ujBody`, `uj_link`, `uj_compile_noovf`, `uj_value_typed` occur 0 times in the tree
(`git grep -w -F`). TypedUv's prose names "the 8 stores": the hardened term has 8 (RESULTS-HARDENED-UJ-0 HU1), so it stays true.

## The objects
`Brownfield/S2B/TypedUj.lean`, `StaticsUj.lean`, `EnvUj.lean`, `TransferUj.lean`, by the tool from TypedUv … TransferUv: renames
(`eUv` → `eUj`, `eTyU` → `eTyUj`, `Γu` → `Γuj`, `ctlU_`/`ownU_`/`lift_tyU` → `…Uj…`, `uv` → `uj`, `Uv` → `Uj`, the stage-0 modules
and names), and `hbyte` on `uj_value_typed`, passed to `UJ.unesc_packed_cvj_value`.

## Predictions
| id | prediction |
|---|---|
| HU9 | The four committed files are byte-equal to the dry run. |
| HU10 | TypedUj GREEN: `uj_typedB` (TypedS's checker's decision on the HARDENED term, not measured before) and the controls as for the plain loop: `ctlUj_untyped` false, `ctlUj_bits` false, `ctlUj_nostore` FALSE (the loop stores, so crc32's store-refusing checker refuses it), `ownUj_untracked` true; `lift_tyUj` by `rfl`. |
| HU11 | StaticsUj, EnvUj, TransferUj GREEN at the first build that compiles them (ONE build, the four modules as targets); `uj_value_typed` has the plain theorem's hypotheses plus `hbyte` (the tool's map-back); every printed axiom set within the three; 0 `sorry`. |
| HU12 | **The red** (attempts/TransferUjMutB.lean, audit): `hbyte` dropped from `uj_value_typed`'s application of `unesc_packed_cvj_value`: **ONE error** there; the site in the addendum. |
| HU13 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
the typed checker refusing the hardened term (then a T or checker finding, not a rename); a hypothesis beyond `hbyte`; an axiom
beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 15:33 PST, before the red is built)
- **bf-582** (`saltbuild EXIT=0`; targets the four modules): 0 errors in both orders, 0 `sorry`; TypedUj 2.6 s, StaticsUj 5.1 s,
  EnvUj 0.9 s, TransferUj 9.7 s; 19 axiom sets, 17 on [propext], `uj_compile_noovf` and `uj_value_typed` on [propext,
  Classical.choice, Quot.sound]. GREEN at the first build.
- **The red** attempts/TransferUjMutB.lean: TransferUj with ` hbyte` dropped from line 45's application of
  `UJ.unesc_packed_cvj_value` by `sed` (`diff`: line 45 only). **HU12's site: :45:93**, the first argument after the dropped one
  (`σ`), by the rule FJ-4's red measured (bf-516 at :49:99: column 99 of its line 49 is `σ`, re-derived from its file), derived by
  codepoint column from the red file. No prediction moves.
