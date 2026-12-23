# PREDICTIONS — STATUS-vir row 722 cares_encode stage 1: the 1.11.0 writer's typed derivation (TypedS's checker, unchanged)

Pinned 2026-12-04 by the 171st vir head on local branch `brownfield-layer`, BEFORE TypedEv exists in the tree and before any build
for it. Stages 0a (5/5) and 0b (6/6) are green. The template is the 1.12.0 writer's stage 1 (PREDICTIONS-CARES-ENCODE-FIXED-TYPED,
8/8: TypedFv), since the two terms differ in len's width only (RESULTS-CARES-ENCODE-CV0 EC5).

## The object
**`Brownfield/S2B/TypedEv.lean`**, written by **tools/mk_cares_encode_typed.py** from TypedFv by 26 counted replacements (the
derive pass's first run found three counts carried over wrong from the 1.12.0 tool: fvTr 6 not 5, eTyE 8 not 7, `/-- FT` 7 not 5;
corrected from the measurement before this pin; then 0 mismatches, no residue). Suffix W: `Γw`, `wvArg`, `wvTa`, `wvTr`, `eTyW`,
`lift_tyW`, `wv_typedB`, `ctlW_untyped`, `ctlW_pair`, `ctlW_nostore`, `ownW_untracked`, `wv_wfB`, `wv_fnOk` (each in 0 files of the
tree before this pin). Dry run: 73 lines. The opened-name census on it: 0 findings.

## Predictions
| id | prediction |
|---|---|
| WT1 | `lift_tyW : lowerT eTyW = tl_cares_encode_mcv` by `rfl`. |
| WT2 | TypedS is reused UNCHANGED (0 lines edited in TypedS, TypedCv or TypedFv). |
| WT3 | `wv_typedB : HasTypeB Γw [true, true] eTyW wvTr` by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]` at most: the 23 loads, 6 stores, len's `bits 32` slot and the `bits 32` return pass. |
| WT4 | (a) the checker on the `tunit`-annotated `EV.eEv` is `false`; (b) on `eTyW` at `prod tbool tint` is `false`; (c) crc32's store-refusing checker on `eTyW` at `wvTr` is **`false`** (six stores). Each by `rfl`. |
| WT5 | `ownW_untracked`: Δ₀ = `[false, false]` gives `true`. |
| WT6 | `Tm.wfB 2 eTyW = true` and `Tm.fnOk eTyW = true` by `rfl`. |
| WT7 | The proof text is TypedFv's (counted on the dry run, with TypedFv as the control: equal): `:= rfl` 3, `:= by rfl` 4, `checkT_sound _ _ _ _ (by rfl)` 1, `set_option maxRecDepth 200000 in` 8. |
| WT8 | **Budget:** 73 lines; ≤ 2 builds at P2 on committed sources; under 60 s; every printed declaration on `[propext]` at most. |

Build: `./logged-build.sh bf-447 Brownfield.S2B.TypedEv` on committed sources (P2, O111).

## What would show this file wrong
- an edit to TypedS, TypedCv or TypedFv; a hand edit to the generated file; an axiom beyond propext;
- a control that reads `true`; this file edited after TypedEv exists in the tree, except a dated addendum.
