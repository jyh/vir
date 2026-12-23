# PREDICTIONS — STATUS-vir row 722 cares_count stage 1: a TypingB derivation for cares_count's cap-var term

Pinned 2026-12-04 by the 169th vir head on local branch `brownfield-layer`, BEFORE the instance file exists in the tree and before
any build for it. The template is this row's cares_size_fixed stage 1 (PREDICTIONS-CARES-SIZE-TYPED, 8/8: TypedZv, one cap, NO
parameters, store-free). It needs only the term and the probe's `eKv` (stage 0a), not stage 0b's port.

## The object
- **`Brownfield/S2B/TypedKv.lean`** (namespace `Brownfield.S2BS`; each of its 13 names occurs nowhere in Brownfield/, by
  `grep -r -F -w`), written by **tools/mk_cares_count_typed.py** from TypedZv.lean under 30 ordered, COUNTED replacements
  (57 occurrences) with a residue check: `Γk := [tcap]`; `kvArg` read from `KV.eKv` under no binder; `kvTa` in Γ₀ alone;
  **`kvTr := .base (.bits .w32)`** (block 10, the default, returns len, an i32); `eTyK := retypeT (kvTa, kvTr) Γk KV.eKv`.
- TypedS, TypedCv, TypedAv, TypedZv and every other existing file are untouched.

## Measured before this pin (no Lean)
- The term: 23 `.letOp` (16 `.m`, 7 `.load`, 0 `.store`) and 7 `.letE` (stage 0a's KC1).
- The generator's dry run: 73 lines, 3,017 B; `diff` against TypedZv.lean: 73 changed lines.
- **The counts:** I wrote the tool's counts as estimates first; a derive pass over TypedZv.lean that ignores them measured 2 wrong
  (Γz 8, not 7; `ZV.eZv` 3, not 2), and both were set from the measurement. The re-run reads 0 mismatches.

## Predictions
| id | prediction |
|---|---|
| KT1 | `lift_tyK : lowerT eTyK = tl_cares_count_mcv` by `rfl`. |
| KT2 | TypedS is reused UNCHANGED (0 lines edited in TypedS, TypedCv, TypedAv or TypedZv). |
| KT3 | `kv_typedB : HasTypeB Γk [true] eTyK kvTr` by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]` at most: the seven loads (each cap a letE-bound variable) and the `bits 32` return pass. |
| KT4 | (a) the checker on the `tunit`-annotated `KV.eKv` is `false`; (b) on `eTyK` at D6's `prod tbool tint` is `false`; (c) crc32's store-refusing checker on `eTyK` at `kvTr` is **`true`** (no store). Each by `rfl`. |
| KT5 | `ownK_untracked`: Δ₀ = `[false]` gives `true`. |
| KT6 | `Tm.wfB 1 eTyK = true` and `Tm.fnOk eTyK = true` by `rfl`. |
| KT7 | The proof text is TypedZv's: `:= rfl` 3, `:= by rfl` 4, `checkT_sound _ _ _ _ (by rfl)` 1, `set_option maxRecDepth 200000 in` 8. |
| KT8 | **Budget:** 73 lines (≤ 90); ≤ 2 builds at P2 on committed sources; under 60 s; every printed declaration on `[propext]` at most. |

Build: `PRIO=P2 ./logged-build.sh bf-426 Brownfield.S2B.TypedKv` on committed sources.

## What would show this file wrong
- a load failing `loadOk`, or the return failing `checkA` at `bits 32`; control (b) TRUE or (c) FALSE;
- a hand edit to TypedKv.lean, or this file edited after TypedKv.lean exists.
