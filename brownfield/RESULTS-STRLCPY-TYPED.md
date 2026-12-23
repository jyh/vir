# RESULTS — STATUS-vir row 585, stage 1: a TypingB derivation for strlcpy's cap-var term (PREDICTIONS-STRLCPY-TYPED, pinned 67ab1a0)

Scored by the 130th vir head on local branch `brownfield-layer`. The order:
1. the pin (67ab1a0);
2. tools/mk_typed_s.py, TypedS.lean (its output, unedited) and TypedSv.lean, committed before any build (f836739);
3. bf-259.

**`Brownfield.S2BS.sv_typedB` is GREEN at the first build** (bf-259: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
TypedS 4.7 s, TypedSv 7.5 s). It states `HasTypeB [tcap, tcap] [true, true] (eTyS dsize) (bits 64)` for every dsize, over
strlcpy's cap-var term with its 5 stores, on **[propext]**. This is the first TypingB derivation through `store` in this campaign.

## Scored
| id | measured | verdict |
|---|---|---|
| TS1 | `lift_tyS`: `lowerT (eTyS dsize) = tl_strlcpy_mcv dsize` by `rfl`, on [propext]. | **HOLDS** |
| TS2 | `checkA_sound`, `checkL_sound` and `checkT_sound` (TypedS) are on **[propext]**. The store case is TypingB's `.store` constructor plus the recursive call. The `Δ.set (capIx as)` index reduced to `Δ.set n` with no rewrite. | **HOLDS** |
| TS3 | `sv_typedB` holds by `checkT_sound _ _ _ _ (by rfl)`, on [propext]. The derivation's kernel evaluation passes all 5 stores, so each store's value typed at `tint`. | **HOLDS** |
| TS4 | (a) `ctlS_untyped`, (b) `ctlS_tint` and (c) `ctlS_nostore` (crc32's store-refusing `S2BT.checkT` on `eTyS 0`) are each `false` by `rfl`, on [propext]. (c) makes the store clause load-bearing: without it the same term is refused. | **HOLDS** |
| TS5 | `ownS_untracked`: the new checker on `eTyS 0` with Δ₀ = `[false, false]` is `true` (by `rfl`). | **HOLDS** |
| TS6 | `sv_wfB`, `sv_fnOk` by `rfl`, on [propext]. | **HOLDS** |
| TS7 | `diff` of TypedCv's lines 55–198 (its two blocks) against TypedS's from its first `mutual` to the line before `end`: **three hunks**. (1) `33a34,36`: the 3-line store clause. (2) `130c128,140`: the one-line store refusal replaced by the 13-line store case. (3) `42,46d44`: `splitB_refl`, which sits between TypedCv's two blocks. It is OPENED from S2BT, not copied, as the pin says, and the slice included it. Outside the slice, TypedS adds its header, the namespace and opens, and the helpers `storeOk`/`capIx` (10 lines). | **HOLDS** |
| TS8 | TypedS **181** lines (≤ 220); TypedSv **69** (≤ 90); **1 build** (≤ 4), `ticket P2`, on committed sources. `maxRecDepth 200000` was carried on each `rfl` of TypedSv from TypedCv and not measured. | **HOLDS** |

## Reading
- **The store rule types the 13 inserted cap rebinds and the 5 stores** with ownership consumed per store (`Δ.set n false`), and TS5
  shows again that Γ₀'s bits are never read. As with crc32, TypingB's ownership is vacuous through T's state tuple. This limit is
  stated, not fixed.
- The checker copy is now GENERIC, so later programs with stores (unescape_one: 3 stores) need only an instance file.

## Next
Stage 2 (PREDICTIONS-STRLCPY-STATICS: statics, transfer, env) is drafted. Stage 3 is SrcInRange over strlcpy's blocks. It needs
new generic R-STEP rules that crc32 never did: a store (the continuation on the written store), a data-dependent `ite` (both
arms), and a load that keeps its success fact. The scan loop (blocks 12–14) is bounded only by the loaded byte, so its offset
bound must come from the load's success (`Store.load` some ⇒ 0 ≤ i < R(p)).
