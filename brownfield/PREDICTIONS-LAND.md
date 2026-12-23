# STATUS-vir row 518: `land` (C `&&`) through stages A and B — predictions, pinned BEFORE any proof or generated file of the row

Written 2026-12-01 by the 113th vir head on local branch `brownfield-layer`, after RESULTS-TYPED-PROBE-B (row 517, u32_add) and
RESULTS-T-PHI (row 516, T lifts the short-circuit phi). **When this file is committed, TL_land_nd.lean is not in the tree, and no
proof of this row exists.** The writer is also the builder. A preview of T's term for land was read before this file. It has 3 tags,
`cmp slt 0 a` for `a > 0`, the phi as the state's sixth component, and the `zext` as a `letE` over an `ite`.

## What it is
Row 517 is one function with one tag. `land` (`int32_t land(int32_t a, int32_t b) { return (a > 0) && (b > 0); }`) has two branches,
a merge, a phi that T carries as a bool state slot (row 516), and a `zext i1`. If the same two stages close on it, the shape is not
u32_add's alone.

## The design (DEFAULTS)
- T `--layer --no-default` on land gives `tl_land_nd` (TL_land_nd.lean).
- The agent's lift `eL a b` is written with ⊢₂ annotations: the state is int × (b32 × (b32 × (b32 × (b32 × (bool × int))))).
- The spec is C's, on the i32 range: from `emp`, the answer is `bits 32` of 1 if 0 < a ∧ 0 < b, else 0.
- Stage B is `land_x86_proved`, at u32_add_x86_proved's standard.
- The proofs go in a new file, `Brownfield/TypedLand.lean`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| L1 | `lowerT (eL a b) = tl_land_nd a b` by `rfl`, and `HasType₂ [] [] (eL a b) b32T`, for every a and b. | the build | either fails | blind |
| L2 | `Fragment.ok (eL a b) = true` for every a and b, and `Tm.ok2 (eL a b) = true` at every in-range a and b. | the build | either fails | blind |
| L3 | The Triple from `emp` with C's answer, for a and b in the i32 range, within the three. It needs only existing bricks (`cmp_slt32`, `ofIntW`) and the existing rules. | the build | it does not close, or needs a new brick | blind |
| L4 | `land_x86_proved`: `compile_x86_proved` instantiated, with the same hypothesis list as u32_add_x86_proved plus the i32 range of a and b. Within the three. | the build | it does not close | blind |
| L5 | **Red first:** the Triple stated with the `||` answer (1 if 0 < a ∨ 0 < b) fails at EXACTLY TWO places, the two leaves where `&&` and `||` differ: the a > 0, b ≤ 0 leaf, and the a ≤ 0 leaf (there the proof never reads b, and `||` still depends on it). *(Corrected before any proof or generated file of this row was committed: c64fe9a said "only on the path where a ≤ 0 < b", which is wrong by C's truth tables, since the answers also differ at a > 0, b ≤ 0.)* | the red build's log, its errors counted in both orders | it proves, or the error count is not 2, or an error is elsewhere | blind |
| L6 | The row closes in ≤ 8 bf builds, counting the red. | `saltbuild EXIT=` lines | > 8 | blind |

**Scoring:** at L4's close, or at 2 vir heads, whichever comes first. **What would show this file wrong:** a row edited after the
first generated or proof file of this row is committed.
