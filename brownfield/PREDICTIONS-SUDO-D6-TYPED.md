# PREDICTIONS — STATUS-vir row 586, stage 1: a TypingB derivation for D6's cap-var term

Pinned 2026-12-02 by the 131st vir head on local branch `brownfield-layer`. It is pinned BEFORE the instance file below exists and
before any build for it. Row 585 stage 1 made TypingB's checker store-capable and GENERIC (TypedS, generated from TypedCv;
RESULTS-STRLCPY-TYPED). This stage reuses it unchanged and adds one instance file, as RESULTS-STRLCPY-TYPED's reading said a
program with stores would need.

## The object
- **`Brownfield/S2B/TypedUv.lean`** (namespace `Brownfield.S2BS`, beside TypedSv; all its names are new). It is TypedSv's instance
  section, re-aimed at `UV.eUv size k`:
  - `Γu := [tcap, tcap]` (Γ₀ = [CAP_from, CAP_user_args]);
  - `uvArg`, the fix's argument tuple, read from the term under its TWO `ofInt .w64` binds (size, k), not strlcpy's one;
  - `uvTa := (inferA (bits64 :: bits64 :: Γu) uvArg).getD tunit`;
  - `uvTr := .prod tbool tint`. D6 RETURNS A POINTER: block 18 returns `pair (bool false) (int 0)` (NULL) or
    `pair (bool true) o`, with o an `.int` offset from the state. strlcpy and crc32 returned `bits 64`.
  - `eTyU size k := retypeT (uvTa, uvTr) Γu (UV.eUv size k)`.
- TypedS, TypedCv and every other existing file are untouched.

**Measured before this pin.** No Lean was run. stage 0a's census (PREDICTIONS-SUDO-D6-CV0) gives 56 letOp: 33 `.m`, 15 load,
8 store. There are 23 inserted letE, each binding a cap projected from the state, so each memory op's cap is a fresh owned variable,
which is TypedS's `loadOk`/`storeOk` shape. TypedS's `checkA` has a `.pair`/`.prod` case (TypedS.lean:33). Sim2B's `VRel` has a
`.pair` case (`w₁ ++ w₂`), so a pair result is a shape the B chain already relates. That matters at stage 4, not here.

## Predictions
| id | prediction |
|---|---|
| TU1 | **The typed lift lands on T's term:** `lowerT (eTyU size k) = tl_unesc_packed_fixed_mcv size k` by `rfl`, for every size and k. |
| TU2 | **No new checker:** TypedS is reused UNCHANGED (0 lines edited in TypedS or TypedCv). The soundness theorems' axioms are the ones bf-259 printed. |
| TU3 | **The derivation:** `HasTypeB Γu [true, true] (eTyU size k) uvTr`, for every size and k, by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]` at most. The kernel evaluation passes all 8 stores, each typing its value at `tint`, and the pointer return at `prod tbool tint`. |
| TU4 | **The controls are false by `rfl`:** (a) the checker on the `tunit`-annotated `UV.eUv 0 0`; (b) the checker on `eTyU 0 0` at result type `.base (.bits .w64)` (strlcpy's), so the pair result type is constrained; (c) **crc32's checker** (`S2BT.checkT`, no store clause) on `eTyU 0 0` at `uvTr`, so the store clause is load-bearing here too. |
| TU5 | **Ownership is still untracked through the tuple:** the checker on `eTyU 0 0` with Δ₀ = `[false, false]` is `true`. |
| TU6 | **C2's statics on the typed term:** `Tm.wfB 2 (eTyU size k) = true` and `Tm.fnOk (eTyU size k) = true`, by `rfl`. |
| TU7 | **The instance is TypedSv's.** `diff` against TypedSv.lean differs only in names, the import, `uvArg`'s match (two letOps), `uvTa`'s context (two bits64 entries), `uvTr`, the arguments (`size k` for `dsize`, `0 0` for `0`), control (b)'s type, and docstrings. |
| TU8 | **Budget:** TypedUv ≤ 90 lines; ≤ 2 builds at P2 on committed sources (≤ 4 counting my own reds); any `maxRecDepth` is carried from TypedSv and stated. |

## What would show this file wrong
- a store value the checker types other than `tint` (TU3 red at a store);
- the pair return failing `checkA` at `prod tbool tint` (the null flag or the offset typed otherwise);
- `uvArg` not found under two letOps (`uvTa` would fall back to `tunit`, so TU3 is red);
- control (b) TRUE: the result type would then not be checked;
- this file edited after TypedUv.lean exists.
