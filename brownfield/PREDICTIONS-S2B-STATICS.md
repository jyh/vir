# STATUS-vir row 571: the static premises of S2B's `compile_refines_noovf` for crc32_z's typed term, and its link to the L2 proofs' `eCv'`. Predictions pinned before any Lean of it

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`, after row 570 (RESULTS-S2B-TYPED 3b01ca3: `hty` and TY6's
`wfB`/`fnOk` hold for `eTy`). **When this file is committed:** no Lean exists for this row.

## The premises (NoOvfSrcB's statement, read from the generated file)
`compile_refines_noovf` takes:
- `hty`, `hw`, `hf`: row 570;
- `hok : Tm.ok2 e = true`;
- `hlen : vs.length = Γ₀.length`;
- `hg : Good vs`;
- `hT : (lower2T Γ₀ e []).2.length < 2 ^ 64`;
- the semantic premises `he`, `hl`, `hm`, `hsrc`, which are not this row's.

Here e = `eTy crc len`, Γ₀ = `[tcap, tcap]`, and vs = `[.const (.cap g), .const (.cap b)]`. Index 0 is `CAP_crc_table`, so it
takes g.

## The object (Brownfield/S2B/StaticsCv.lean)
- `cvBody`: the typed term under its two `ofInt .w64` binds, read from `eTy 0 0` by a match. It names no crc or len.
- The premises above, as theorems, for every crc, len, g, b.
- The link `raiseT (lowerT (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len))) = CVS.eCv' crc b len g`. `raiseT ∘ lowerT`
  sets every annotation to `tunit`, so this says that S2B's source instance and the term the L2 proofs (rows 565, 567) are about
  differ only in annotations.

## Predictions
| id | prediction |
|---|---|
| SF1 | `cv_ok2 : inRange crc = true → inRange len = true → Tm.ok2 (eTy crc len) = true`. The two hypotheses are the only crc/len-dependent part: `show` exposes them, and `Tm.ok2 cvBody = true` is by `rfl`. Control, by `rfl`: `Tm.ok2 (eTy (2 ^ 63) 0) = false`. |
| SF2 | `cv_hT : (lower2T [tcap, tcap] (eTy crc len) []).2.length < 2 ^ 64`. The table's length is that of `eTy 0 0`'s, by `rfl` (no lowering branches on a constant's value: `lower2A` maps `.int n` to `[BitVec.ofInt 64 n]`). The closed length is then decided. No length is typed in. |
| SF3 | `cv_good : Good [.const (.cap g), .const (.cap b)]` and `cv_hlen`, by `simp`/`rfl`. |
| SF4 | `cv_link` holds by `rfl` for every crc, len, g, b. |
| SF5 | **The link's mutant** (attempts/StaticsCvMutA.lean, pinned at its commit, before its run) swaps vs to `[cap b, cap g]` and is RED with **ONE error, at its `rfl`**. Without this red, SF4's green could be read as indifferent to the order. |
| SF6 | **Budget:** ≤ 90 lines, ≤ 3 builds for StaticsCv, plus the mutant's one run, at P2. All on `[propext, Classical.choice, Quot.sound]` at most. |

**What would show this file wrong:** a lowering that branches on crc or len (SF2's `rfl` stuck); `Tm.ok2` reading a constant of
the body out of range (SF1's `rfl` false); a link that needs the other order (SF4 red, SF5 green); a row edited after the first build.

## Pin (added at the mutant's commit, before its run)
attempts/StaticsCvMutA.lean: **ONE error, at :13:105** (the `rfl` of `cv_link_swapped`). Any other count or place scores SF5 FALSE. (The column is 0-based, computed from the file; a first typed figure, :13:113, was wrong and was replaced before this commit.)
