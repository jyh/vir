# PREDICTIONS — STATUS-vir row 585, stage 1: a TypingB derivation for strlcpy's cap-var term (crc32's row 570, now with STORES)

Pinned 2026-12-02 by the 130th vir head on local branch `brownfield-layer`, after stage 0b (PREDICTIONS-STRLCPY-CV, bf-256 green),
BEFORE any Lean for this stage exists and before any build for it.

## What the term needs (measured on Brownfield/TL_strlcpy_mcv.lean at this commit, by a scratch census of its text)
- 1 fix (`.code true`), 13 `letE` (one cap rebind before each memory op), 39 `letOp` (26 `.m`, 8 `load`, 5 `store`, 0 alloc,
  0 free), 29 `ite`, 30 `app`, 14 `ret`; 0 lam, inl, inr, case; 0 cap constants. crc32's term had 0 stores.
- The 8 loads are `[.var 0, idx]` (idx a projection or `prim .sub [prim .add [proj, 1], 1]`). The 5 stores are
  `[.var 0, proj, v]` with v = `.var 1` four times (a `toIntU .w8` result: Sig2 gives toIntU's result `.int`) and `.const (.int 0)`
  once (the NUL).
- **TypedCv's checker refuses every store** (`| .letOp _ _ _ _, _ => false`; its soundness case for store is `simp [checkT] at h`).
  So the derivation needs a store clause: TypingB's `store` rule (TypingB.lean:65) consumes the cap variable's mask bit
  (`Δ.set n false`) and binds a fresh owned cap.

## The object (two files)
- **Brownfield/S2B/TypedS.lean, generic:** TypedCv's checker and soundness blocks (`checkA`/`checkL`/`checkT` and their `_sound`),
  COPIED by a script (tools/mk_typed_s.py) into namespace `Brownfield.S2BS`. The additions are written in the script and nowhere
  else:
  - one `checkT` clause for `.letOp .store`, with helpers `storeOk` (Γ[n] = tcap, Δ[n] = true) and `capIx`;
  - one soundness case built from TypingB's `.store` constructor, replacing the copied refusal.
  `opTy`, `retypeA/L/T`, `loadOk` and `splitB_refl` are opened from `Brownfield.S2BT`, not copied.
- **Brownfield/S2B/TypedSv.lean, the instance:**
  - `Γs := [tcap, tcap]` (Γ₀ = [CAP_src, CAP_dst]);
  - `svArg` is the entry's argument tuple, read from `SV.eSv 0` by a match under its one `ofInt .w64` bind;
  - `svTa := inferA (bits 64 :: Γs) svArg`, `svTr := bits 64` (block 15 returns a `subNsw .w64` result);
  - `eTyS dsize := retypeT (svTa, svTr) Γs (SV.eSv dsize)`.

## Predictions
| id | prediction |
|---|---|
| TS1 | **The typed lift lands on T's term:** `lowerT (eTyS dsize) = tl_strlcpy_mcv dsize` by `rfl`, for every dsize. |
| TS2 | **The store-capable checker is sound:** the three soundness theorems in TypedS build on the three axioms at most, no `sorry`. |
| TS3 | **The derivation:** `HasTypeB Γs [true, true] (eTyS dsize) svTr`, for every dsize, by `checkT_sound` and `rfl`. Each of the 5 stores types its value at `tint`. |
| TS4 | **The controls are false by `rfl`:** (a) the new checker on the `tunit`-annotated `SV.eSv 0`; (b) the new checker on `eTyS 0` at result type `tint`; (c) **crc32's checker** (`S2BT.checkT`, no store clause) on `eTyS 0` at `svTr`, so the store clause is load-bearing. |
| TS5 | **Ownership is still untracked through the tuple:** the new checker on `eTyS 0` with Δ₀ = `[false, false]` is `true`. Each store consumes the letE-bound cap variable's bit; Γ₀'s bits are never read. |
| TS6 | **C2's statics on the typed term:** `Tm.wfB 2 (eTyS dsize) = true` and `Tm.fnOk (eTyS dsize) = true`, by `rfl`. |
| TS7 | **The copy is a copy.** A `diff` of TypedS's checker and soundness blocks against TypedCv's differs only by the namespace, the two helpers, the store clause and the store case. |
| TS8 | **Budget:** TypedS ≤ 220 lines and TypedSv ≤ 90; ≤ 4 builds at P2 on committed sources; any `maxRecDepth` raise is carried from TypedCv and stated. |

**What would show this file wrong:**
- a store value the checker types other than `tint` (TS3 red at a store);
- the store soundness case needing more than the `.store` constructor and the recursive call;
- the `Δ.set` index failing to reduce under `rfl` (TS3 stuck);
- a row edited after TypedS exists.
