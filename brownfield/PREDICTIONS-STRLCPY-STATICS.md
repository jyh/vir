# PREDICTIONS — STATUS-vir row 585, stage 2: strlcpy's static premises and its value carried onto the typed instance (crc32's rows 571–572)

Written 2026-12-02 by the 130th vir head on local branch `brownfield-layer`, after stage 1 (PREDICTIONS-STRLCPY-TYPED), before any
Lean for this stage existed. **Order, stated exactly:** this file was written first. StaticsSv.lean and TransferSv.lean were then
DRAFTED in the working tree (uncommitted, unbuilt) while stage 1's build queued. EnvSv.lean was drafted in the same act as its row,
SS6, which was added then (with SS4's budget widened to three files). This pin is committed after the drafts, before them, and
before any build for them. No other row was edited after the drafts were written.

## The object (three files: crc32's StaticsCv, TransferCv and EnvCv re-aimed; hand-written, no spliced term)
- **Brownfield/S2B/StaticsSv.lean** (namespace `Brownfield.S2BS`), for `eTyS dsize` (stage 1):
  - `svBody` is the typed term under its ONE `ofInt .w64` bind;
  - `sv_ok2`: `Tm.ok2 (eTyS dsize) = true` when `inRange dsize`, by one `show` of the unfolded shape and `rfl`; control
    `ctlS_ok2_big` at dsize = 2^63 is `false` by `rfl`;
  - `sv_hT`: the lowered table's length is independent of dsize and `< 2^64`;
  - `sv_good`: `Good [cap s, cap d]`, one value per Γ₀ slot in Γ₀'s order; `sv_hlen`: its length is `Γs.length`;
  - `sv_link`: `raiseT (lowerT (instL 0 [cap s, cap d] (eTyS dsize))) = SV.eSv' d s dsize` by `rfl`.
- **Brownfield/S2B/TransferSv.lean:**
  - `sv_lowerT_link`, `sv_frag_typed` and `sv_frag_eSv'` (by `rfl`);
  - `sv_value_typed`: every ⟶₂ run of the typed instance `instL 0 [cap s, cap d] (eTyS dsize)` that returns, returns
    `ofInt 64 L`, and leaves src unchanged and dst holding `cpy d s D L fs fd`. The proof is through S1: `s1_refines`, the link
    and `s1_converse`, as cv_value_typed.

## Predictions
| id | prediction |
|---|---|
| SS1 | `sv_ok2` is green with a `show ((inRange dsize && true) && Tm.ok2 svBody) = true`, one bind's shape. `ctlS_ok2_big` is `false` by `rfl`. |
| SS2 | `sv_hT`, `sv_good`, `sv_hlen` and `sv_link` are green. **`sv_link` holds by `rfl` with Γ₀'s order [cap s, cap d]**, which is the order of `eSv'`'s substitution (stage 0b). |
| SS3 | `sv_value_typed` is green on the three axioms, from `SV.strlcpy_cv_value` with no new ⟶₂ lemma. Its hypotheses are strlcpy_cv_value's six facts plus the frame (σ, σf, hP, hd, hwf). Its post is strlcpy_cv_value's PostV, read through `valOf`. |
| SS6 | **EnvSv.lean** (namespace `Brownfield.S2BE`, beside crc32's EnvCv): `sv_compile_noovf` is green on the three axioms. It is crc32's `cv_compile_noovf` with strlcpy's premises: `envRel_cap2 hs hd` UNCHANGED (generic), `loader_ok`, and `hsrc` open. The compiled run starts from `[scaleLay s, Ls, scaleLay d, Ld]`. **No store-specific premise appears**: compile_refines_noovf asks nothing of a store beyond typing. |
| SS4 | **Budget:** ≤ 70 + ≤ 60 + ≤ 40 lines; ≤ 3 builds at P2 on committed sources (one build of `Brownfield.S2B.EnvSv` and `Brownfield.S2B.TransferSv` together). `maxRecDepth 200000` is carried on each `rfl` over the term, as crc32's were. |
| SS5 | **A pinned red** (attempts/, audit mode, one line): `sv_link` with the cap list in the other order, `[cap d, cap s]`, gives **TWO errors, both on `sv_link`**: the rfl-theorem check at the declaration and the term's mismatch (the count RESULTS-STRLCPY-CV §What happened records for a failed `:= rfl`). 0 errors elsewhere. |

**What would show this file wrong:** a static premise that fails for strlcpy and held for crc32 (a store-shaped premise S2B checks
that crc32 never reached); a new ⟶₂ lemma; any axiom beyond the three; a row edited after StaticsSv exists.
