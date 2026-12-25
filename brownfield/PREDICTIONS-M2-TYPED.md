# PREDICTIONS — STATUS-vir row 600, stage 1: a TypingB derivation for m2's cap-var term (D6's stage 1 shape, PREDICTIONS-SUDO-D6-TYPED)

Pinned 2026-12-02 by the 135th vir head on local branch `brownfield-layer`, BEFORE Brownfield/S2B/TypedMv.lean is written and before
any build of it. It needs only stage 0a's term (RESULTS-M2-CV0), not stage 0b, so it is pinned while stage 0b's builds wait in the
queue; its build fires after bf-324.

## The object
- **Brownfield/S2B/TypedMv.lean** (namespace `Brownfield.S2BS`), TypedUv.lean re-aimed: `Γm := [tcap, tcap]` (Γ₀ = [CAP_from,
  CAP_user_args]); `mvArg` is the fix's argument tuple under ONE `ofInt .w64` bind (size); `mvTa := inferA (bits64 :: Γm) mvArg`;
  `mvTr := .prod tbool tint` (m2 returns `pair (bool true) o`, a pointer into user_args); `eTyM size := retypeT (mvTa, mvTr) Γm
  (MV.eMv size)`.

## Predictions
| id | prediction |
|---|---|
| MT1 | **The typed lift lands on T's term:** `lift_tyM : lowerT (eTyM size) = tl_unesc_m2_mcv size` by `rfl`, for every size. |
| MT2 | **No new checker:** TypedS and TypedCv are reused UNCHANGED (0 lines edited). |
| MT3 | **The derivation:** `mv_typedB : HasTypeB Γm [true, true] (eTyM size) mvTr`, for every size, by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]` at most. The kernel evaluation passes all 10 stores, each typing its value at `tint`, and the pointer return at `prod tbool tint`. |
| MT4 | **The controls are false by `rfl`:** (a) the checker on the `tunit`-annotated `MV.eMv 0`; (b) the checker on `eTyM 0` at `.base (.bits .w64)`; (c) crc32's checker (`S2BT.checkT`, no store clause) on `eTyM 0` at `mvTr`. |
| MT5 | **Ownership is untracked through the tuple:** the checker on `eTyM 0` with Δ₀ = `[false, false]` is `true`. |
| MT6 | **C2's statics on the typed term:** `Tm.wfB 2 (eTyM size) = true` and `Tm.fnOk (eTyM size) = true`, by `rfl`. |
| MT7 | **The instance is TypedUv's.** `diff` against TypedUv.lean differs only in names, the import, `mvArg`'s match (ONE letOp), `mvTa`'s context (one bits64 entry), the arguments (`size` for `size k`, `0` for `0 0`), and docstrings. `mvTr` is TypedUv's `uvTr`. |
| MT8 | **Budget:** TypedMv ≤ 75 lines; ≤ 2 builds at P2 on committed sources; the `maxRecDepth 200000` options are TypedUv's, carried and stated. |

## What would show this file wrong
- a store value the checker types other than `tint`; the pointer return failing `checkA` at `prod tbool tint`; `mvArg` not found
  under one letOp (`mvTa` falls back to `tunit`, and MT3 is red); control (b) TRUE; this file edited after TypedMv.lean exists.
