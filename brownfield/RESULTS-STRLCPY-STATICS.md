# RESULTS — STATUS-vir row 585, stage 2: strlcpy's statics, its value on the typed instance, and env (PREDICTIONS-STRLCPY-STATICS, c0e8a88)

Scored by the 130th vir head on local branch `brownfield-layer`. The order:
1. the pin (c0e8a88). Its own text states that the three Lean files were DRAFTED, uncommitted and unbuilt, before it was committed,
   and that SS6 was added with EnvSv's draft.
2. StaticsSv, TransferSv and EnvSv (52f3967).
3. bf-260 green, with SS5's red writer and mutant committed before the red ran (71a0da6).
4. bf-261, the red (5644669).

**GREEN at the first build** (bf-260: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; StaticsSv 12 s, EnvSv 3.5 s,
TransferSv 24 s).
- `Brownfield.S2BE.sv_compile_noovf`: every returning ⟶₂ run of strlcpy's typed S2B instance is matched by a compiled word run that
  ends `done` with a VRel-related result. Its one open premise is `hsrc`, which is stage 3.
- `Brownfield.S2BS.sv_value_typed`: such a run returns `ofInt 64 L` and leaves dst holding `cpy`.
- Both are on `[propext, Classical.choice, Quot.sound]`; every static premise is on [propext].

## Scored
| id | measured | verdict |
|---|---|---|
| SS1 | `sv_ok2` is green with `show ((inRange dsize && true) && Tm.ok2 svBody) = true`, one bind's shape. `ctlS_ok2_big` (dsize = 2^63) is `false` by `rfl`. | **HOLDS** |
| SS2 | `sv_hT`, `sv_good`, `sv_hlen` and **`sv_link` by `rfl` with [cap s, cap d]**, all on [propext]. | **HOLDS** |
| SS3 | `sv_value_typed` is green on the three axioms. It is TransferCv's proof text with strlcpy's names: `s1_refines`, the link, `s1_converse`, `SV.strlcpy_cv_value`. **No new ⟶₂ lemma.** | **HOLDS** |
| SS6 | `sv_compile_noovf` is green on the three axioms. It uses `envRel_cap2 hs hd` UNCHANGED, `loader_ok`, and `VIRC.B.compile_refines_noovf` with stage 1's `sv_typedB`, `sv_wfB` and `sv_fnOk`. No premise of compile_refines_noovf is specific to a store. | **HOLDS** |
| SS4 | **63 + 55 + 30 lines** (≤ 70, 60, 40); **1 build** (≤ 3), `ticket P2`, on committed sources. `maxRecDepth 200000` was carried on each `rfl` over the term and not measured. | **HOLDS** |
| SS5 | attempts/StaticsSvMutL.lean (one line, :54: the cap list `[cap d, cap s]`), bf-261 `saltbuild EXIT=1`. **TWO errors, both on `sv_link`:** :52:0 (the rfl-theorem check at the `set_option … in` that heads the declaration) and :54:101 (the term). 0 errors elsewhere. | **HOLDS** |

## Reading
- The S2B side of strlcpy is complete up to `hsrc`. A program WITH stores passes compile_refines_noovf's static and environment
  premises with no new generic piece. The one generic piece the stores needed was the checker's store clause (stage 1).
- SS5 confirms the count rule recorded in RESULTS-STRLCPY-CV: a failed `:= rfl` theorem reports two errors.

## Limits
- Partial correctness only (as crc32's TransferCv): a run that returns, returns the value.
- `hsrc` (SrcInRange) is stage 3, pinned at f6e7ada.
