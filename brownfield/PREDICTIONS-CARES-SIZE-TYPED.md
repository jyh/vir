# PREDICTIONS — STATUS-vir row 722, stage 1: a TypingB derivation for cares_size_fixed's cap-var term

Pinned 2026-12-04 by the 169th vir head on local branch `brownfield-layer`. It is pinned BEFORE the instance file below exists and
before any build for it. Row 588 stage 1 (PREDICTIONS-ADLER-TYPED, RESULTS-ADLER-TYPED: 8 of 8 HOLD) typed adler32_z's cap-var
term (ONE cap, store-free, a `bits 64` result) by TypedS, unchanged, with one instance file (TypedAv). This stage does the same for
c-ares 1.12.0's `cares_size_fixed`, from TypedAv by a counted tool. It does not read stage 0b's port (GreenCaresSizeCvV): it needs
only the term and the probe's `eZv` (stage 0a, RESULTS-CARES-SIZE-CV0).

## The object
- **`Brownfield/S2B/TypedZv.lean`** (namespace `Brownfield.S2BS`; each of its 13 names occurs nowhere in Brownfield/ before it,
  measured by `grep -r -F -w`), written by **tools/mk_cares_size_typed.py** from TypedAv.lean under 34 ordered, COUNTED
  replacements (45 occurrences), with a residue check (nothing of adler's survives; `D6` once, in control (b)'s docstring):
  - `Γz := [tcap]` (Γ₀ = [CAP_name]);
  - **the term has NO parameters**, so the instance drops adler's two `ofInt .w64` binds: `zvArg` is read from `ZV.eZv` as its
    own `.app _ x` (no binder before the fix), `zvTa := (inferA Γz zvArg).getD tunit` (Γ₀ alone, no `bits64 ::` prefix), and
    every `(adler len : Int)` binder and application goes: `eTyZ : Tm₂ := retypeT (zvTa, zvTr) Γz ZV.eZv`;
  - `zvTr := .base (.bits .w64)` (block 3, the default, returns `n + 2`).
- TypedS, TypedCv, TypedAv and every other existing file are untouched.

## Measured before this pin (no Lean)
- The term (TL_cares_size_fixed_mcv.lean): 6 `.letOp` = 5 `.m` + 1 `.load` + 0 `.store`, and 1 inserted `.letE` (before the load);
  2 `.ret` (the letE's bound term and the default's). Stage 0a's CZ1 read the same 6 and 1.
- The generator's dry run: 74 lines, 3,030 B; `diff` against TypedAv.lean: 82 changed lines.
- **The counts:** I wrote four whole-word counts in the tool before deriving them (Γa 7, avArg 1, avTa 1, avTr 6). A derive pass
  over TypedAv.lean that ignores the typed values (applying the 34 replacements in order) then measured all 34; **0 mismatches**.

## Predictions
| id | prediction |
|---|---|
| ZT1 | **The typed lift lands on T's term:** `lowerT eTyZ = tl_cares_size_fixed_mcv` by `rfl`. |
| ZT2 | **No new checker:** TypedS is reused UNCHANGED (0 lines edited in TypedS, TypedCv or TypedAv). |
| ZT3 | **The derivation:** `HasTypeB Γz [true] eTyZ zvTr` by `checkT_sound _ _ _ _ (by rfl)`, on `[propext]` at most. The kernel evaluation passes the one load (its cap the letE-bound variable) and the `bits 64` return. |
| ZT4 | **The controls:** (a) the checker on the `tunit`-annotated `ZV.eZv` is `false` by `rfl`; (b) the checker on `eTyZ` at D6's `prod tbool tint` is `false` by `rfl`; (c) crc32's store-refusing checker (`S2BT.checkT`) on `eTyZ` at `zvTr` is **`true`** (no store, as adler's TA4 (c)). |
| ZT5 | **Ownership is still untracked through the tuple:** the checker on `eTyZ` with Δ₀ = `[false]` is `true`. |
| ZT6 | **C2's statics on the typed term:** `Tm.wfB 1 eTyZ = true` and `Tm.fnOk eTyZ = true`, by `rfl`. |
| ZT7 | **The instance is TypedAv's.** `diff` against TypedAv.lean differs only in the header, the import, Γz, the argument match (no binders), zvTa's context, the dropped `(adler len : Int)` binders and their applications, names, and docstrings. The proof text (`rfl`, `by rfl`, `checkT_sound _ _ _ _ (by rfl)`) is unchanged. |
| ZT8 | **Budget:** TypedZv is 74 lines (≤ 90). ≤ 2 builds at P2 on committed sources; the module builds in under 60 s (TypedAv: 4.4 s at bf-290). Each `maxRecDepth 200000` is TypedAv's, carried and not measured. Every printed declaration is on `[propext]` at most. |

Build: `PRIO=P2 ./logged-build.sh bf-416 Brownfield.S2B.TypedZv` on committed sources.

## What would show this file wrong
- the load failing `loadOk` (its cap not the letE-bound owned variable), or the return failing `checkA` at `bits 64`;
- `zvArg` not matching `.app _ x` (`zvTa` falls back to `tunit`, so ZT3 is red);
- control (b) TRUE: the result type would then not be checked; control (c) FALSE: a store or another clause would differ;
- a hand edit to TypedZv.lean, or this file edited after TypedZv.lean exists.
