# RESULTS — STATUS-vir row 586, stage 1: a TypingB derivation for D6's cap-var term (PREDICTIONS-SUDO-D6-TYPED, pinned 1544375)

Scored by the 131st vir head on local branch `brownfield-layer`. The order:
1. the pin (1544375);
2. TypedUv.lean, written by counted replacements from TypedSv and committed before any build (cef3b8f);
3. bf-275.

**`Brownfield.S2BS.uv_typedB` is GREEN at the first build** (bf-275: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
TypedUv 2.6 s).
- It states `HasTypeB [tcap, tcap] [true, true] (eTyU size k) (prod tbool tint)` for every size and k, over D6's cap-var term,
  with its 8 stores and its POINTER result, on **[propext]**.
- It is the first TypingB derivation in this campaign at a pair result type.

## Scored
| id | measured | verdict |
|---|---|---|
| TU1 | `lift_tyU`: `lowerT (eTyU size k) = tl_unesc_packed_fixed_mcv size k` by `rfl`, for every size and k, on [propext]. | **HOLDS** |
| TU2 | TypedS and TypedCv are unchanged (`git diff --name-only 1544375..cef3b8f` lists TypedUv.lean only). The checker's soundness theorems were not rebuilt (their oleans are bf-259's). | **HOLDS** |
| TU3 | `uv_typedB` holds by `checkT_sound _ _ _ _ (by rfl)`, on [propext]. The kernel evaluation passes the 8 stores at `tint` and the pointer return at `prod tbool tint`. | **HOLDS** |
| TU4 | (a) `ctlU_untyped`, (b) `ctlU_bits` (result type `bits 64`, strlcpy's) and (c) `ctlU_nostore` (crc32's store-refusing checker) are each `false` by `rfl`, on [propext]. | **HOLDS** |
| TU5 | `ownU_untracked`: Δ₀ = `[false, false]` gives `true`. As with crc32 and strlcpy, Γ₀'s mask is never read through T's state tuple. | **HOLDS** |
| TU6 | `uv_wfB`, `uv_fnOk` by `rfl`, on [propext]. | **HOLDS** |
| TU7 | The `diff` against TypedSv.lean shows the docstring, the import, Γu, `uvArg`'s match (two letOps), `uvTa`'s context (two bits64 entries), `uvTr := .prod tbool tint`, `eTyU (size k)`, the eight theorem names, control (b)'s type, and the `#print` lines. Nothing else differs. | **HOLDS** |
| TU8 | TypedUv is **71** lines (≤ 90). **1 build** (≤ 2), `ticket P2`, on committed sources. `maxRecDepth 200000` was carried from TypedSv on each `rfl` and not measured. | **HOLDS** |

## Reading
- TypedS (row 585) types a third program's term with NO change. The pair result costs one type annotation (`uvTr`), and the
  checker's `.pair`/`.prod` case covers it.
- The limit is unchanged: TypingB's ownership is vacuous through T's state tuple (TU5).
