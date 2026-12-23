# PREDICTIONS — STATUS-vir row 722 cares_encode_fixed stage 1: a TypingB derivation for the writer's two-cap term (TypedFv)

Pinned 2026-12-04 by the 170th vir head on local branch `brownfield-layer`, BEFORE TypedFv exists in the tree and before any build
for it. Stages 0a and 0b are green (RESULTS-CARES-ENCODE-FIXED-CV0, -CV). Template: this row's cares_count stage 1
(PREDICTIONS-CARES-COUNT-TYPED, 8/8; TypedKv), whose shape (NO parameters) the writer shares; the writer adds a second cap and
six stores.

## The object
- **`Brownfield/S2B/TypedFv.lean`**, written by **tools/mk_cares_encode_fixed_typed.py** from TypedKv by 33 counted replacements,
  every count from its `--derive` pass (0 mismatches, no residue of the count's names), opened 'x'. TypedS is reused unchanged.
  Γ₀ = `Γe := [tcap, tcap]`; `fvArg` (the fix's argument tuple); `fvTa := inferA Γe fvArg`; `fvTr := .base (.bits .w32)` (block
  32, the default, returns retval); `eTyE := retypeT (fvTa, fvTr) Γe FV.eFv`.
- **Names:** the capital suffix is E, not F: TypedSf already declares Γf, eTyF, lift_tyF, ctlF_untyped, ctlF_nostore and
  ownF_untracked (measured: 6 of the F names occupied; every E and fv name occupied in 0 files, with Γk found as the control).

## Measured before this pin (no Lean)
- The dry run (scratch): 73 lines, 8 `#print axioms`; proof text `:= rfl` 3, `:= by rfl` 4, `checkT_sound _ _ _ _ (by rfl)` 1,
  `set_option maxRecDepth 200000 in` 8: TypedKv's.
- The term: 78 letOps (49 `.m`, 23 loads, 6 stores) and 29 letE (stage 0a). Earlier typed stages built in 1.0–7.5 s (TypedKv
  1.2 s at 23 letOps; D6's TypedUv 2.6 s at 56).

## Predictions
| id | prediction |
|---|---|
| FT1 | `lift_tyE : lowerT eTyE = tl_cares_encode_fixed_mcv` by `rfl`. |
| FT2 | TypedS is reused UNCHANGED (0 lines edited in TypedS, TypedCv or TypedKv). |
| FT3 | `fv_typedB : HasTypeB Γe [true, true] eTyE fvTr` by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]` at most: the 23 loads and 6 stores (each cap a letE-bound variable) and the `bits 32` return pass. |
| FT4 | (a) the checker on the `tunit`-annotated `FV.eFv` is `false`; (b) on `eTyE` at D6's `prod tbool tint` is `false`; (c) crc32's store-refusing checker on `eTyE` at `fvTr` is **`false`** (six stores: the store clause is LOAD-BEARING here, as it was not for the count). Each by `rfl`. |
| FT5 | `ownE_untracked`: Δ₀ = `[false, false]` gives `true`. |
| FT6 | `Tm.wfB 2 eTyE = true` and `Tm.fnOk eTyE = true` by `rfl`. |
| FT7 | The proof text is TypedKv's: `:= rfl` 3, `:= by rfl` 4, `checkT_sound _ _ _ _ (by rfl)` 1, `set_option maxRecDepth 200000 in` 8. |
| FT8 | **Budget:** 73 lines (≤ 90); ≤ 2 builds at P2 on committed sources; under 60 s; every printed declaration on `[propext]` at most. |

Build: `PRIO=P2 ./logged-build.sh bf-437 Brownfield.S2B.TypedFv` on committed sources.

## What would show this file wrong
- an edit to TypedS or any existing file; an axiom beyond propext; a raised limit;
- FT4 (c) reading `true` (a store the crc32 checker does not see); this file edited after TypedFv exists, except a dated addendum.
