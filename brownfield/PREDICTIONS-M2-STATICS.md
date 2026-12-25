# PREDICTIONS — STATUS-vir row 600, stage 2: m2's statics, env and link (D6's stage 2 shape, arm (S): no value transfer)

Pinned 2026-12-02 by the 135th vir head on local branch `brownfield-layer`, BEFORE StaticsMv, EnvMv and TransferMv exist and before
any build. Stages 0a, 0b and 1 are scored (RESULTS-M2-CV0, RESULTS-M2-CV, RESULTS-M2-TYPED).

## The object (written after this pin, from D6's files with m2's names)
- **Brownfield/S2B/StaticsMv.lean** (StaticsUv re-aimed, ONE `ofInt .w64` bind): `mvBody`, `mv_ok2` (inRange size), the control
  `ctlM_ok2_big` (size 2^63), `mv_hT_len`/`mv_hT`, `mv_good`, `mv_hlen`, and `mv_link : raiseT (lowerT (instL 0 [cap fr, cap ua]
  (eTyM size))) = MV.eMv' ua size fr := rfl`.
- **Brownfield/S2B/EnvMv.lean** (EnvUv re-aimed): `mv_compile_noovf`, ONE application of `VIRC.B.compile_refines_noovf` with
  `envRel_cap2 hf hu` (from's cap first) and `loader_ok`; `SrcInRange` stays a hypothesis (stage 3).
- **Brownfield/S2B/TransferMv.lean** (TransferUv's three LINK lemmas only): `mv_lowerT_link`, `mv_frag_typed`, `mv_frag_eMv'`.
  **No `mv_value_typed`**: arm (S) carries no value. Stage 4's `mv_noFaultP` will use these three, as D6's `uv_noFaultP` does.
- **The red, attempts/StaticsMvMutL.lean**, written by a script: `mv_link`'s cap list reversed (`[cap ua, cap fr]`).

## Predictions
| id | prediction |
|---|---|
| MS1 | `mv_ok2`, `mv_hT`, `mv_good`, `mv_hlen` and `mv_link` are green; `ctlM_ok2_big` is `false` by `rfl`. `mv_ok2`'s `show` has ONE `inRange` conjunct (D6's had two). |
| MS2 | `mv_compile_noovf` is green on `[propext, Classical.choice, Quot.sound]` at most, by ONE application of `compile_refines_noovf`, with exactly D6's argument list less `k`'s. |
| MS3 | TransferMv's three link lemmas are green by `rfl`. |
| MS4 | All three files are green within ≤ 2 builds (`saltbuild EXIT=0`, 0 errors in both orders, no `sorry`), targets EnvMv and TransferMv at P2 on committed sources. |
| MS5 | **The red** (mv_link's caps reversed): `saltbuild EXIT=1`, every error at `mv_link` and none elsewhere. A failed `rfl` statement prints two messages at one declaration (RESULTS-M2-CV's MC3), so the count is 2, counted in both orders. |
| MS6 | **Budget:** StaticsMv ≤ 60 lines, EnvMv ≤ 35, TransferMv ≤ 35; 0 edits to existing files. |

## What would show this wrong
- `mv_ok2`'s `show` not matching Tm.ok2's unfolding at one letOp; `mv_link` false at Γ₀'s order (from first); an argument of
  compile_refines_noovf that needs a new lemma; MS5's red at a second declaration; this file edited after the three exist.
