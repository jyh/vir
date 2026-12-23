# RESULTS — STATUS-vir row 722, stage 1: a TypingB derivation for cares_size_fixed's cap-var term (PREDICTIONS-CARES-SIZE-TYPED, pinned daabe8d)

Scored by the 169th vir head on local branch `brownfield-layer`. The order:
1. the pin, with tools/mk_cares_size_typed.py (daabe8d, 13:49:41);
2. TypedZv.lean, written once by the tool, cmp-equal to the pre-pin dry run, committed before any build (5a9a4cd, 13:49:45);
3. bf-416.

**`Brownfield.S2BS.zv_typedB` is GREEN at the first build** (bf-416: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
TypedZv 1.0 s). It states `HasTypeB [tcap] [true] eTyZ (.base (.bits .w64))` over c-ares 1.12.0's `cares_size_fixed` cap-var term,
its one load and its `bits 64` result, on **[propext]**. This is the first S2B typing of a term with no parameters.

## Scored
| id | measured | verdict |
|---|---|---|
| ZT1 | `lift_tyZ : lowerT eTyZ = tl_cares_size_fixed_mcv` by `rfl`, on [propext]. | **HOLDS** |
| ZT2 | `git diff --name-only --diff-filter=MDR daabe8d..HEAD` lists 0 files; the stage adds one Lean file. TypedS, TypedCv and TypedAv are untouched. | **HOLDS** |
| ZT3 | `zv_typedB` by `checkT_sound _ _ _ _ (by rfl)` on [propext]: the kernel evaluation passed the load (its cap the letE-bound variable) and the `bits 64` return. | **HOLDS** |
| ZT4 | (a) `ctlZ_untyped` and (b) `ctlZ_pair` are `false` by `rfl`; (c) `ctlZ_nostore`, crc32's store-refusing checker on `eTyZ`, is **`true`** by `rfl`. Each on [propext]. | **HOLDS** |
| ZT5 | `ownZ_untracked`: Δ₀ = `[false]` gives `true`. | **HOLDS** |
| ZT6 | `zv_wfB : Tm.wfB 1 eTyZ = true` and `zv_fnOk` by `rfl`, on [propext]. | **HOLDS** |
| ZT7 | The tool's 34 replacements are of the pinned kinds only (header, import, Γz, the argument match, zvTa's context, the dropped binders and applications, names, docstrings). The proof text is TypedAv's: `:= rfl` 3, `:= by rfl` 4, `checkT_sound _ _ _ _ (by rfl)` 1 and `set_option maxRecDepth 200000 in` 8, in both files. | **HOLDS** |
| ZT8 | **74** lines (≤ 90). **1 build** (≤ 2), `ticket P2`, on committed sources; TypedZv built in 1.0 s (< 60 s). Every printed declaration is on [propext]. | **HOLDS** |

**8 of 8 HOLD.**

## Reading
- TypedS types a fifth program's term with no change, and the parameterless shape changes only the instance (the argument is
  read under no binder; `inferA` runs in Γ₀ alone).
- Disclosed in the pin and re-stated: four whole-word counts in the tool were written before they were derived; the derive pass
  measured all 34 equal.

**Next:** stage 2 (STATICS: env, transfer) for cares_size_fixed on adler's template (StaticsAv, EnvAv, TransferAv), pinned first.
