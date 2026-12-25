# RESULTS — STATUS-vir row 705, stage 1: a TypingB derivation for p1's cap-var term (PREDICTIONS-SUDO-P1-TYPED, pinned 345cfc4)

Scored by the 168th vir head on local branch `brownfield-layer`. The order:
1. the pin, with tools/mk_unesc_p1_typed.py (345cfc4);
2. TypedUp.lean, written once by the tool and committed before any build (8aa9c75);
3. bf-404.

**`Brownfield.S2BS.up_typedB` is GREEN at the first build** (bf-404: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
TypedUp 2.4 s). It states `HasTypeB [tcap, tcap] [true, true] (eTyUp size k) (prod tbool tint)` for every size and k, over p1's
cap-var term (the VULNERABLE loop), with its 8 stores and its pointer result, on **[propext]**.

## Scored
| id | measured | verdict |
|---|---|---|
| TP1 | `lift_tyUp`: `lowerT (eTyUp size k) = tl_unesc_packed_mcv size k` by `rfl`, for every size and k, on [propext]. | **HOLDS** |
| TP2 | TypedS, TypedCv and TypedUv are unchanged: `git diff --name-only 345cfc4 8aa9c75` lists TypedUp.lean only. | **HOLDS** |
| TP3 | `up_typedB` holds by `checkT_sound _ _ _ _ (by rfl)` on [propext]: the kernel evaluation passes the 8 stores at `tint` and the pointer return at `prod tbool tint`. | **HOLDS** |
| TP4 | (a) `ctlUp_untyped`, (b) `ctlUp_bits` and (c) `ctlUp_nostore` are each `false` by `rfl`, on [propext]. | **HOLDS** |
| TP5 | `ownUp_untracked`: Δ₀ = `[false, false]` gives `true`. | **HOLDS** |
| TP6 | `up_wfB`, `up_fnOk` by `rfl`, on [propext]. | **HOLDS** |
| TP7 | Undoing the tool's named replacements and its import/return literals gives TypedUv.lean back except the header block (a scratch round trip before the build). The proof text is unchanged. | **HOLDS** |
| TP8 | **72** lines (≤ 90). **1 build** (≤ 2), `ticket P2`, on committed sources (it waited 31 min for the lock); TypedUp built in 2.4 s (< 60 s). `maxRecDepth 200000` was carried and not measured. | **HOLDS** |

## Reading
- TypedS types a fourth program's term with no change. The first cut of the generator missed the qualified names in the
  `#print axioms` lines, and its counted guard refused it before any write (recorded in the pin).
