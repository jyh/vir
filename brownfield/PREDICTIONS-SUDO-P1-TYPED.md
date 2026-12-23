# PREDICTIONS — STATUS-vir row 705, stage 1: a TypingB derivation for p1's cap-var term

Pinned 2026-12-04 by the 168th vir head on local branch `brownfield-layer`. It is pinned BEFORE the instance file below exists and
before any build for it. Row 586 stage 1 (PREDICTIONS-SUDO-D6-TYPED, RESULTS-SUDO-D6-TYPED) typed D6's cap-var term by TypedS,
unchanged, with one instance file (TypedUv). This stage does the same for p1, the template file renamed by a counted tool. It does
not read stage 0b's port (GreenUnescD6P1CvV): it needs only the term and the probe's `eUp` (stage 0a, RESULTS-SUDO-P1-CV0).

## The object
- **`Brownfield/S2B/TypedUp.lean`** (namespace `Brownfield.S2BS`, beside TypedUv; all its names are new), written by
  **tools/mk_unesc_p1_typed.py** from TypedUv.lean under COUNTED replacements (each names its expected count, derived by script
  over TypedUv; the tool refuses on any other count, and on a name that survives):
  - `Γp := [tcap, tcap]` (Γ₀ = [CAP_from, CAP_user_args], the same header as D6's);
  - `upArg`, the fix's argument tuple, read from `UP.eUp 0 0` under its TWO `ofInt .w64` binds (size, k), D6's match unchanged;
  - `upTa := (inferA (bits64 :: bits64 :: Γp) upArg).getD tunit`;
  - `upTr := .prod tbool tint`. p1 RETURNS A POINTER too: block 12 (for.end, the default) returns `pair (bool true) (int 0)`,
    user_args itself, on both of its branches. p1 has NO NULL return (D6 had one).
  - `eTyUp size k := retypeT (upTa, upTr) Γp (UP.eUp size k)`.
- TypedS, TypedCv, TypedUv and every other existing file are untouched.

## Measured before this pin (no Lean)
- p1's cap-var term (TL_unesc_packed_mcv.lean): 46 `.letOp` = 24 `.m` + 14 `.load` + 8 `.store`, and 22 inserted `.letE`, one
  per memory op (stage 0a's PC1, re-counted). D6's: 56 = 33 + 15 + 8, and 23. Every memory op's cap is a fresh owned variable,
  TypedS's `loadOk`/`storeOk` shape. The term's two `.ret` atoms are both `pair (bool true) (int 0)`.
- The generator's dry run: 20 named replacements (UV.eUv 3, tl_unesc_packed_fixed_mcv 1, Γu 8, uvArg 2, uvTa 2, uvTr 6, eTyU 8,
  the eight theorem names 2 each, the docstrings' TU ids 1/1/3/1/1) and 3 literal blocks (the header, the return sentence, the
  import); 72 lines, 3,399 B.
- **The tool failed first, and that is the record:** its first cut excluded a preceding `.` from a name's boundary, so the
  qualified names in the `#print axioms` lines were not renamed, and the survival check was blind the same way. The counted
  guard refused it (11 counts off). The boundary was fixed and every count re-derived by script.

## Predictions
| id | prediction |
|---|---|
| TP1 | **The typed lift lands on T's term:** `lowerT (eTyUp size k) = tl_unesc_packed_mcv size k` by `rfl`, for every size and k. |
| TP2 | **No new checker:** TypedS is reused UNCHANGED (0 lines edited in TypedS, TypedCv or TypedUv). |
| TP3 | **The derivation:** `HasTypeB Γp [true, true] (eTyUp size k) upTr`, for every size and k, by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]` at most. The kernel evaluation passes all 8 stores at `tint` and the pointer return at `prod tbool tint`. |
| TP4 | **The controls are false by `rfl`:** (a) the checker on the `tunit`-annotated `UP.eUp 0 0`; (b) the checker on `eTyUp 0 0` at `.base (.bits .w64)`; (c) crc32's store-refusing checker (`S2BT.checkT`) on `eTyUp 0 0` at `upTr`. |
| TP5 | **Ownership is still untracked through the tuple:** the checker on `eTyUp 0 0` with Δ₀ = `[false, false]` is `true`. |
| TP6 | **C2's statics on the typed term:** `Tm.wfB 2 (eTyUp size k) = true` and `Tm.fnOk (eTyUp size k) = true`, by `rfl`. |
| TP7 | **The instance is TypedUv's.** `diff` against TypedUv.lean shows only the header docstring, the import, the replaced names (theorem names and their `#print` lines included) and upTa's return sentence. The proof text is unchanged. |
| TP8 | **Budget:** TypedUp is 72 lines (≤ 90). ≤ 2 builds at P2 on committed sources; the module builds in under 60 s (TypedUv: 2.6 s). `maxRecDepth 200000` is carried from TypedUv on each `rfl` and not measured. |

Build: `PRIO=P2 ./logged-build.sh bf-404 Brownfield.S2B.TypedUp` on committed sources.

## What would show this file wrong
- a store value the checker types other than `tint` (TP3 red at a store);
- the pointer return failing `checkA` at `prod tbool tint`;
- `upArg` not found under two letOps (`upTa` falls back to `tunit`, so TP3 is red);
- control (b) TRUE: the result type would then not be checked;
- a hand edit to TypedUp.lean, or this file edited after TypedUp.lean exists.
