# RESULTS — STATUS-vir row 586, stage 2: D6's statics, env and value transfer (PREDICTIONS-SUDO-D6-STATICS, pinned baa780f)

Scored by the 131st vir head on local branch `brownfield-layer`. The order:
1. the pin (baa780f), conditional on stages 0b and 1;
2. StaticsUv, EnvUv and TransferUv, and the red StaticsUvMutL, committed before any build (57c4233);
3. bf-276 (green), then bf-277 (the red).

The condition was met before bf-276 ran: bf-272 (stage 0b) and bf-275 (stage 1) were both `saltbuild EXIT=0`.

**GREEN at the first build** (bf-276: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; StaticsUv 5.9 s, EnvUv 1.2 s,
TransferUv 10 s).
- `Brownfield.S2BE.uv_compile_noovf` (D6's S2B instance compiled by S1∘S2 against the scaled loader, its result VRel-related at
  `prod tbool tint`) and `Brownfield.S2BS.uv_value_typed` (D6's value carried onto the typed instance) are on
  `[propext, Classical.choice, Quot.sound]`.
- Every static lemma is on [propext].

## Scored
| id | measured | verdict |
|---|---|---|
| US1 | `uv_ok2` is green by crc32's two-bind `show`; `ctlU_ok2_big` (size = 2⁶³) is `false` by `rfl`. Both on [propext]. | **HOLDS** |
| US2 | `uv_hT`, `uv_good`, `uv_hlen` and `uv_link` are green. `uv_link` holds by `rfl` with Γ₀'s order [cap fr, cap ua]. All on [propext]. | **HOLDS** |
| US3 | `uv_value_typed` is green on the three axioms, from `UV.unesc_packed_cv_value`. It is strlcpy's `sv_value_typed` proof text after names (written by counted replacements). No ⟶₂ lemma is new. | **HOLDS** |
| US4 | `uv_compile_noovf` is green on the three axioms. Its premises are `envRel_cap2 hf hu` (generic, unchanged), `loader_ok`, and `hsrc` open. **No pair-specific premise appears**: the pointer result enters only through `uvTr`. | **HOLDS** |
| US5 | bf-277 (attempts/StaticsUvMutL.lean, one line, :54) gave `saltbuild EXIT=1` with **TWO errors, both on `uv_link`**: :52:0 "Not a definitional equality" (the declaration, whose docstring opens at :52) and :54:107 "Type mismatch" (the `rfl` term). There are 0 errors elsewhere. | **HOLDS** |
| US6 | **Lines:** StaticsUv 63 ≤ 70, EnvUv 31 ≤ 40, TransferUv 57 ≤ 70. **Builds:** 2 ≤ 3 (one green, one pinned red), `ticket P2`, on committed sources. `maxRecDepth 200000` was carried on each `rfl` over the term and not measured. 0 edits to existing files (RESULTS-SUDO-D6-SRC UR6's census). | **HOLDS** |

## Reading
- Three of compile_refines_noovf's four semantic premises hold for D6 with the generic pieces unchanged. The fourth, SrcInRange,
  is stage 3 (RESULTS-SUDO-D6-SRC, green).
- A pair result costs the S2B chain nothing beyond its type: VRel's `.pair` case is generic.
