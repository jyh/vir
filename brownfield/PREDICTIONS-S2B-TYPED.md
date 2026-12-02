# STATUS-vir row 570: SURVEY-S2B-TYPING §4 part (ii) — a TypingB derivation for crc32's cap-var term. Predictions pinned before any Lean of it

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`, after rows 568–569 (RESULTS-S2B-PROBE 93c0a08,
RESULTS-S2B-CHAIN ee55c7f: S2's chain re-runs over TypingB with 0 proof edits). **When this file is committed:** no Lean exists for
this row.

## What the term needs first (measured on Brownfield/TL_crc32_cv.lean and Brownfield/Lift.lean at this commit)
- `eCv crc len = raiseT (tl_crc32_cv crc len)`, and `raiseT` annotates every binder `tunit` (Lift.lean: "the annotation is
  arbitrary"). TypingB's load rule needs the annotation `tint`, its mop rule needs `.base q.res`, and a cap rebind needs `tcap`.
  So **`eCv` cannot be typed as lifted. A typed re-annotation comes first**, and S2's compiler reads these annotations for its
  word layout.
- Annotation sites: 1 `fix` (`.code true`, applied where it is defined, to a tuple), 18 `letE`, and 108 `letOp`. There are 0 `lam`,
  0 `inl`/`inr` and 0 `case`. 13 `app`s and 12 `ite`s carry no annotation.
- The 18 loads all have the shape `[.var n, idx]`, where idx is a `prim .add` or a tuple projection. 19 `ret`s, all projections of a
  tuple.
- The fix's result type is `bits 64`. It is derived, not chosen: RefuteCrc32Cv's kernel-checked `zrunCv` ends `doneB64` on this
  term's lowering.

## The object (one file, Brownfield/S2B/TypedCv.lean)
- `opTy` gives a letOp's type from its operator: load ↦ tint, store/alloc ↦ tcap, free ↦ tunit, `.m q` ↦ `.base q.res`.
- `retypeT fx Γ` re-annotates a Tm₂ structurally. A letOp gets `opTy`; a letE gets `inferT` of its (re-annotated) bound term; every
  fix gets `fx`.
- `eTy crc len := retypeT (cvTa, bits 64) [tcap, tcap] (eCv crc len)`. Here `cvTa` is `inferA` of the term's own argument tuple
  under the two `ofInt .w64` binds, read from `eCv 0 0` by a match.
- `checkA`/`checkL`/`checkT` are a Bool checker for TypingB. It makes the deterministic choices: SplitB as `SplitB Δ Δ Δ`; a fix body
  checked at `replicate (|Γ|+2) false`. It refuses alloc, store, free, lam, inl, inr and case (they are not in this term).
- `checkA_sound`/`checkL_sound`/`checkT_sound` take a checker's `true` to TypingB's judgement, by mutual structural recursion.

## Predictions
| id | prediction |
|---|---|
| TY1 | **The typed lift still lands on T's term:** `lowerT (eTy crc len) = tl_crc32_cv crc len` by `rfl`, for every crc and len. |
| TY2 | **The checker is sound:** the three soundness theorems build, on `[propext]` at most from the three axioms (no `sorry`). |
| TY3 | **The derivation:** `HasTypeB [tcap, tcap] [true, true] (eTy crc len) (.base (.bits .w64))` for every crc and len, by `checkT_sound` and kernel evaluation (`rfl`). |
| TY4 | **The controls fail where they must**, each by `rfl` to `false`. The checker on the `tunit`-annotated `eCv 0 0` (the annotations are needed). The checker on `eTy 0 0` at result type `tint` (the result type is constrained). |
| TY5 | **TypingB tracks no ownership through a tuple** (measured, a limit made visible). The checker on `eTy 0 0` with Δ₀ = `[false, false]` is `true` too: each load reads the mask that its letE rebind grants, and never Γ₀'s. |
| TY6 | **C2's statics on the typed term:** `Tm.wfB 2 (eTy crc len) = true` and `Tm.fnOk (eTy crc len) = true` by `rfl`. |
| TY7 | **Budget:** ≤ 230 lines, ≤ 4 builds at P2. A `maxRecDepth` raise, if needed, is carried and stated. |

**What would show this file wrong:** a load whose index the checker types `bits` rather than `tint` (TY3 red at a load); a recursive
call whose tuple's type differs from the initial tuple's (TY3 red at an `app`); `retypeT` compiled by well-founded recursion, so
that `rfl` cannot unfold it (TY1/TY3 red with a stuck term); a row edited after the first build.
