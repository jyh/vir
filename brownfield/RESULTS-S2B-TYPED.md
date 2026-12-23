# STATUS-vir row 570: a TypingB derivation for crc32_z's cap-var term — results against PREDICTIONS-S2B-TYPED (2aaf126)

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`. The order:
- the predictions 2aaf126;
- Brownfield/S2B/TypedCv.lean, committed before any build (d7dbb1f);
- bf-207 GREEN at the first build.

**crc32_z's cap-var term, re-annotated, is typed by TypingB for every crc and len:**
`cv_typedB : HasTypeB [tcap, tcap] [true, true] (eTy crc len) (.base (.bits .w64))`, on `[propext]`. The proof is a Bool checker
for TypingB, proved sound by mutual structural recursion and run by the kernel. The re-annotation is erased by `lowerT`, so
`lowerT (eTy crc len) = tl_crc32_cv crc len` holds by `rfl`. **This is SURVEY-S2B-TYPING §4's part (ii) for crc32_z.** With rows
568–569, every premise of the S2B chain's `compile_refines_noovf` that is about the term's TYPE now holds for this term.

## Scored
| id | measured | verdict |
|---|---|---|
| TY1 | `lift_ty : lowerT (eTy crc len) = tl_crc32_cv crc len := rfl`, on `[propext]`. `retypeT` compiled structurally: an `rfl` through it reduced. | **HOLDS** |
| TY2 | `checkT_sound` (with `checkA_sound` and `checkL_sound`, one mutual block) is on `[propext]`. No `sorry` in the log. | **HOLDS** |
| TY3 | `cv_typedB` is on `[propext]`, by `checkT_sound _ _ _ _ (by rfl)`. No load index typed `bits`, and no recursive call's tuple differed from the initial one (either would have made the checker return false). | **HOLDS** |
| TY4 | `ctl_untyped : checkT Γc [true, true] (CVS.eCv 0 0) cvTr = false` and `ctl_tint : checkT Γc [true, true] (eTy 0 0) tint = false`, both by `rfl`. The checker refuses the `tunit` lift and the wrong result type. It is a check that can fail on this very family. | **HOLDS** |
| TY5 | `own_untracked : checkT Γc [false, false] (eTy 0 0) cvTr = true`. **TypingB tracks no ownership through the state tuple.** Each load reads the mask that its `letE tcap` rebind grants (`decide (τ₁ = tcap)`), never Γ₀'s. | **HOLDS** (a limit, measured) |
| TY6 | `cv_wfB : Tm.wfB 2 (eTy crc len) = true` and `cv_fnOk : Tm.fnOk (eTy crc len) = true`, by `rfl`, on `[propext]`. | **HOLDS** |
| TY7 | **254 lines, against ≤ 230: FALSE on lines.** 1 build, against ≤ 4. All seven instance theorems carry `maxRecDepth 200000`, copied from the family. Whether any of them needs it was not measured. | **PART FALSE** |

## What it means
- Part (ii) needed no change to T. One pass over Tm₂ (`retypeT`, 30 lines) supplies the annotations, and a sound checker (about
  150 lines) types the result. Both are generic: neither names crc32. The only crc32-specific inputs are the fix's two types. The
  argument type is `inferA` of the term's own tuple. The result type is `bits 64`, from RefuteCrc32Cv's `zrunCv`.
- TY5 is a property of TypingB, not of crc32. It is the price of SURVEY §2's weakening: the compiler's proof never used ownership,
  so TypingB dropped it, and it no longer rejects a term that shares a cap through a tuple. crc32_z only loads (18 loads, 0
  stores, allocs or frees), so sharing cannot change a value. A term that stores through a shared cap would also be typed. Its
  safety then rests on L2's separation-logic proof, as crc32's does (rows 565, 567), not on the typing.

## What remains for the S2B route on crc32_z
- The remaining premises of `compile_refines_noovf`:
  - `Tm.ok2` (its int constants in range: needs `inRange crc` and `inRange len`);
  - the code-length bound `hT`;
  - `Good [cap g, cap b]`;
  - the semantic premises: `EnvRel`, `Layout`, `MemRel`, `SrcInRange`.
- The link between `eTy`'s instance and the L2 proofs' `eCv'`. The two differ only in annotations, and L2's step relation would
  have to be shown to ignore them.
- SURVEY §4 part (iii): Driver and S3 for n caps and a `bits 64` result.

## Limits
- The derivation is for the open term over Γ₀ = `[tcap, tcap]`. Whether S2B's `instL` instance equals `eCv'` up to annotations is
  not shown here.
- `cvTa` is computed, not printed. The statement fixes it by definition, and the kernel checked the derivation at it.
