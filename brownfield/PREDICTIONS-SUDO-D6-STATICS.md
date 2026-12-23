# PREDICTIONS — STATUS-vir row 586, stage 2: D6's statics, env and value transfer (S2B's compile_refines_noovf, all but SrcInRange)

Pinned 2026-12-02 by the 131st vir head on local branch `brownfield-layer`, BEFORE any of the three files below exists. It is
**CONDITIONAL on stages 0b (PREDICTIONS-SUDO-D6-CV) and 1 (PREDICTIONS-SUDO-D6-TYPED) going green**: both are queued unbuilt
(bf-272, bf-275) at this pin. If either is red, this file's premises are re-read before any stage 2 draft is built, and the
re-read is recorded here as an addendum, never as an edit. Row 585 did this on its two-bind side (crc32) and its store side
(strlcpy). D6 has crc32's TWO `ofInt .w64` binds (size, k) and strlcpy's stores, plus one new thing: a POINTER result
(`prod tbool tint`).

## The object (three files; namespaces as row 585's)
- **`Brownfield/S2B/StaticsUv.lean`** (`Brownfield.S2BS`): crc32's StaticsCv shape (two binds) over stage 1's `eTyU`.
  - `uvBody` under the two binds;
  - `uv_ok2 size k` from `inRange size` and `inRange k`, and the control `ctlU_ok2_big` (`size = 2^63`);
  - `uv_hT_len`, `uv_hT`;
  - `uv_good fr ua` and `uv_hlen fr ua`, with Γ₀'s order [cap fr, cap ua];
  - `uv_link : raiseT (lowerT (instL 0 [cap fr, cap ua] (eTyU size k))) = UV.eUv' ua size fr k` by `rfl`.
- **`Brownfield/S2B/EnvUv.lean`** (`Brownfield.S2BE`): `uv_compile_noovf`, strlcpy's `sv_compile_noovf` with D6's premises:
  - `envRel_cap2 hf hu` (from's cap first, Γ₀'s order) and `loader_ok`;
  - `hsrc` open;
  - the compiled run starts from `[scaleLay fr, Lf, scaleLay ua, Lu]`;
  - its result is VRel-related at `uvTr = prod tbool tint`.
- **`Brownfield/S2B/TransferUv.lean`** (`Brownfield.S2BS`): `uv_lowerT_link`, `uv_frag_typed`, `uv_frag_eUv'` and `uv_value_typed`.
  The last is strlcpy's `sv_value_typed` proof over `UV.unesc_packed_cv_value`:
  - every returning ⟶₂ run of the typed instance returns `vOfP (joinS fr ff 0 zs) D` (user_args itself, `pair (bool true)
    (int 0)`, when the joined output fits D = size's size_t reading, else NULL);
  - from is unchanged, and user_args holds `hOfP ua fu (joinS …) D`.

## Predictions
| id | prediction |
|---|---|
| US1 | `uv_ok2` is green by crc32's `show ((inRange size && true) && ((inRange k && true) && Tm.ok2 uvBody)) = true`. `ctlU_ok2_big` is `false` by `rfl`. |
| US2 | `uv_hT`, `uv_good`, `uv_hlen` and `uv_link` are green. **`uv_link` holds by `rfl` with Γ₀'s order [cap fr, cap ua]**, which is the order of `eUv'`'s substitution (stage 0b). |
| US3 | `uv_value_typed` is green on the three axioms, from `UV.unesc_packed_cv_value`, with NO new ⟶₂ lemma and strlcpy's proof text after names. Its hypotheses are unesc_packed_cv_value's (hsz, hk, hne, hseg) plus the frame (σ, σf, hP, hd, hwf). |
| US4 | **EnvUv:** `uv_compile_noovf` is green on the three axioms, as `sv_compile_noovf` with D6's premises: `envRel_cap2` UNCHANGED, `loader_ok`, `hsrc` open. **No pair-specific premise appears**: compile_refines_noovf is generic in the result type, and the pointer result enters only through `uvTr`. |
| US5 | **A pinned red** (attempts/, audit mode, one line): `uv_link` with the cap list in the other order, `[cap ua, cap fr]`, gives **TWO errors, both on `uv_link`**: the declaration-level check and the term's mismatch (the failed `:= rfl` rule). 0 errors elsewhere. |
| US6 | **Budget:** StaticsUv ≤ 70 lines, EnvUv ≤ 40, TransferUv ≤ 70. ≤ 3 builds at P2 on committed sources (one build of target `Brownfield.S2B.EnvUv` and `Brownfield.S2B.TransferUv` together). `maxRecDepth 200000` is carried on each `rfl` over the term, as in row 585. 0 edits to any existing file. |

## What would show this file wrong
- a static premise that fails for D6 and held for strlcpy (a pair-result premise that S2B checks and the earlier programs never
  reached);
- a new ⟶₂ lemma;
- any axiom beyond the three;
- `uv_link` needing Γ₀'s order other than [cap fr, cap ua];
- a row edited after StaticsUv exists (an addendum for a red at stage 0b or 1 is allowed, and is dated).
