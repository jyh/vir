# STATUS-vir row 573, stage 3: SrcInRange carried from `eCv'` to the typed instance — PARTIAL results against PREDICTIONS-S2B-SRC-B (2af34be)

Written 2026-12-01 by the 127th vir head on local branch `brownfield-layer`. **The generic part is DONE; the program part waits on
stage 2** (SrcTyped imports stage 2's `crc32_cv_srcInRange`, which carries s4's sorry).

**`Brownfield.ST.srcInRange_transfer` is GREEN** (receipt bf-232, `saltbuild EXIT=0`). For two closed fragment terms with ONE
`lowerT`, `SrcInRange (t, σ) → SrcInRange (t', σ)`. It goes through `inRangeRun_of_src` (the B copy) at t; at t′ it goes through S1's `sim_step`, `normalize`, and the converse of `match_stepInR`. It names no program. Every S2B program whose L2 proofs are about the tunit-annotated term reuses it.

## Scored
| id | measured | verdict |
|---|---|---|
| SB1 | bf-214 RED, 3 errors in SrcTransfer: two folded-goal ascriptions (`eval_isV`'s inl/inr) and one implicit that defeated structural termination (`isV_inR`). bf-215 has 0 errors in SrcTransfer. Receipt bf-232 EXIT=0. **2 builds** against ≤ 5, and **154 lines** against ≤ 160. The axioms are `[propext, Quot.sound]` (eval_isV, ARel.inR_conv) and the three (src_of_irRun, srcInRange_transfer). Its closure (tools/import_closure.py) has none of the original chain modules. No compiler file and no B file is edited by it. | **HOLDS** |
| SB2 | The converse needs ONE fact beyond `Good`'s definition: a self-evaluating atom has the shape `IsV`, and `IsV` atoms are `InR₂` (`eval_isV` and `isV_inR`, which are one fact in two lemmas). No hypothesis about any program enters SrcTransfer. | **HOLDS** |
| SB3 | `cv_srcInRange_typed` (SrcTyped.lean, 20 lines by `wc -l`) is committed but has NEVER BEEN BUILT: its import SrcCv fails, so lake builds no dependent (bf-231 names it 0 times). It depends on `crc32_cv_srcInRange` (stage 2). | **OPEN** |
| SB4 | Not run (it is pinned after SB3's green). | **OPEN** |

## Limits
- It carries in-range-ness across annotations only.
- `src_of_irRun` reads every intermediate configuration through `sim_step`, so it is as strong as S1's simulation: one ⟶₂ step is matched by ≥ 1 IR step.
