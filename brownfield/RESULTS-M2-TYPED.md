# RESULTS — STATUS-vir row 600 stage 1: a TypingB derivation for m2's cap-var term (PREDICTIONS-M2-TYPED, pinned 0259fbb)

Scored by the 135th vir head on local branch `brownfield-layer`. Brownfield/S2B/TypedMv.lean was committed at c481567, after the pin
and before its first build, bf-325 (fired after bf-324 left the lock).

**GREEN at the first build** (bf-325: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; TypedMv built in 2.2 s). All eight
printed theorems are on `[propext]`.

| id | measured | verdict |
|---|---|---|
| MT1 | `lift_tyM : lowerT (eTyM size) = tl_unesc_m2_mcv size` by `rfl`. | **HOLDS** |
| MT2 | `git diff 0259fbb HEAD` on TypedS.lean and TypedCv.lean: 0 files. | **HOLDS** |
| MT3 | `mv_typedB : HasTypeB Γm [true, true] (eTyM size) mvTr` by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]`: the 10 stores and the pointer return pass the kernel's evaluation. | **HOLDS** |
| MT4 | `ctlM_untyped`, `ctlM_bits` and `ctlM_nostore` are each `false` by `rfl`. | **HOLDS** |
| MT5 | `ownM_untracked`: the checker with Δ₀ = `[false, false]` is `true`. | **HOLDS** |
| MT6 | `mv_wfB` (wfB 2) and `mv_fnOk` by `rfl`. | **HOLDS** |
| MT7 | `diff` against TypedUv.lean: names, the import, `mvArg`'s match under ONE letOp, `mvTa`'s context (one bits64 entry), the arguments, docstrings; `mvTr` is `uvTr`. | **HOLDS** |
| MT8 | 71 lines (≤ 75); 1 build (≤ 2) at `ticket P2` on committed sources; the `maxRecDepth 200000` options are TypedUv's. | **HOLDS** |

## Reading
- m2's cap-var term is TypingB-typed, by the checker that typed D6, with no edit to it. Stages 0a, 0b and 1 each went green at
  their first build: 3 builds and 1 red so far against the survey's 10–17 band.
