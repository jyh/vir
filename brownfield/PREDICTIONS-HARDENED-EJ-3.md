# PREDICTIONS — STATUS-vir row 738, the 1.11.0 writer's stages 1+2: the typed hardened instance and its two values carried onto it

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree. Stage 0 is
scored whole (RESULTS-HARDENED-EJ-0..2, 14/14). Template: the fixed writer's stages 1+2 (PREDICTIONS-HARDENED-FJ-4, 5/5). The red's
site is fixed in a dated addendum before the red is built.

## The objects (derived by tools/mk_cares_enc_cvj_s12.py, committed with this pin)
`Brownfield/S2B/TypedEj.lean`, `StaticsEj.lean`, `EnvEj.lean`, `TransferEj.lean` from the plain writer's TypedEv, StaticsEv, EnvEv,
TransferEv by ORDERED renames: the 1.11.0 files name their family `wv`/`W` in the shared namespace Brownfield.S2BS (and S2BE), so
the hardened family is `wj`/`Wj` (`wv` → `wj`, `Γw` → `Γwj`, `eTyW` → `eTyWj`, `ctlW_` → `ctlWj_`, `ownW_` → `ownWj_`,
`lift_tyW` → `lift_tyWj`; a `git grep` before the pin found the `wj` family nowhere in the tree), plus the stage-0 names (`EV.` →
`EJ.`, `eEv` → `eEj`, `cares_p1_cv_` → `cares_p1_cvj_`, the probe, the TL term, the Green modules). Hand edits: `hbyte` on
`wj_value_typed` and `wj_value_typed_tight`, passed to `EJ.cares_p1_cvj_value{,_tight}`; WT3's docstring counts the hardened loads
(37 = 23 + 14). The tool's self-check (names mapped back through an injective inverse): only the provenance lines, that docstring and
the four `hbyte` lines differ from the sources. `tools/open_census.py --dry` over the four: 0 findings.

## Predictions
| id | prediction |
|---|---|
| HQ1 | The four committed files are byte-equal to the dry run. |
| HQ2 | TypedEj GREEN: `wj_typedB` (the checker's decision on the HARDENED 1.11.0 writer, not measured before) and the controls as for the plain writer: `ctlWj_untyped` false, `ctlWj_pair` false, `ctlWj_nostore` FALSE (the writer stores), `ownWj_untracked` true; `lift_tyWj` by `rfl`. |
| HQ3 | StaticsEj, EnvEj, TransferEj GREEN at the first build that compiles them; `wj_value_typed` and `wj_value_typed_tight` have the plain theorems' hypotheses plus `hbyte`; every printed axiom set within the three; 0 `sorry`. |
| HQ4 | **The red** (attempts/TransferEjMutB.lean, audit): `hbyte` dropped from `wj_value_typed`'s application of `EJ.cares_p1_cvj_value`: **ONE error** there (the argument `σ` standing where `hbyte` is expected); the site in the addendum. |
| HQ5 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
the checker refusing the hardened writer's typed term (a poison statement's shape outside the typing rules); a control flipping; an
axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the build, the red's site (2026-12-05 12:46 PST, before the red is built)
- **bf-527** (the four files): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; 19 printed axiom sets, 16
  on [propext] (`wj_typedB` and every control among them) and 3 (`wj_compile_noovf`, `wj_value_typed`, `wj_value_typed_tight`) on
  [propext, Classical.choice, Quot.sound].
- **The red** attempts/TransferEjMutB.lean: line 49 with `hbyte` dropped from `wj_value_typed`'s application (`diff`: that line
  only). **HQ4's site: :49:96**, the argument `σ` standing where `hbyte` is expected, by codepoint column from the file (the fixed
  writer's :49:99 less the 3 characters `cares_p1_` is shorter than `cares_fixed_`). No prediction moves.
