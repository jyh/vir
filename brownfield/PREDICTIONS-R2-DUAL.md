# STATUS-vir row 514: plant_R2's DUAL, in the int mode and the layer mode — predictions, pinned BEFORE any proof

Written 2026-11-30 by the 113th vir head on local branch `brownfield-layer`, after RESULTS-TL-GREEN Addendum 1 (G4). **No proof file
for this row exists when this file is committed, and T's interpreter has not been run on this row's input.** The writer is also
the builder, so each row is a COUNT read from build logs and git.

## What it is
plant_R2 (`object/plant_R2.c`) clamps n to 17 where sum_copy clamps it to 16, so with n ≥ 17 it writes `buf[16]`, one past the
16-cell `buf`. The spike showed only the S1 witness (`r2_witness`, BF9: on a 17-cell `src` of 7s the run sticks at the STORE
`buf[16]`, the symptom line, while the plant is the clamp line). No triple for plant_R2 has been refuted, in either mode.

## The design (DEFAULTS)
- **The contract is green's own**, in each mode: `green` (int) and `greenL` (layer, n an i32). At p = 0, n = 17, L = 17 and src
  cells 0, every hypothesis holds (min 17 16 = 16 ≤ 17; cells in 0..255; n in the i32 range).
- **The store** is the one `alloc 17` makes from the empty store (`wstore17`), as G4's `wstore` is for `alloc 16`.
- **The shape** is the spike's `r1_refuted`: `alloc_axiom`, the triple's safety, `s1_nostick`, and a stuck witness by `decide`.
- **The step bound** is read from T's reference interpreter on this input, in each mode, and declared in the red file's header
  before any kernel run.
- New walks go in their own file (`Brownfield/R2Refute.lean`), so nothing already built is re-elaborated.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| R2a | `r2_refuted (Q) : ¬ Triple (RegionAt 0 17 (fun _ => 0)) (eR2 0 17) Q` is kernel-checked, within the three. | the build log of R2Refute.lean | it does not close, or an axiom outside the three | INFORMED (`r1_refuted`'s shape) |
| R2b | `r2_refutedL`, the same over `raiseT (tl_plant_R2 0 17)`, is kernel-checked, within the three. | the same log | as R2a | INFORMED (G4) |
| R2c | In BOTH modes the witness sticks at the STORE whose operands are (cap 17, int 16), never at a load. So the dual's fault is at the symptom line, as BF9's witness is. | `stuckAtStore17_16` by `decide`, each mode | the run sticks anywhere else, or does not stick | INFORMED (BF9 on cells 7) |
| R2d | Each mode's statement form holds: green's (resp. greenL's) statement, with plant_R2 in place of sum_copy, is false. | `green_false_R2`, `greenL_false_R2` | either fails | blind |
| R2e | **Red first:** the same shape over the GREEN term (sum_copy at n = 17, L = 17), in each mode, fails at the witness's `decide` alone. That is EXACTLY one error per mode, and the controls (green finishes with 0 at n = 17) hold. | the red build's log, its errors counted in both orders | any other error, or the witness holds over the green term | blind |
| R2f | The row closes in ≤ 4 bf builds (red and green, both modes), with no `mopR` walk. | `saltbuild EXIT=` lines in this row's bf logs | > 4 builds, or a walk is needed | INFORMED (G4: 2 builds) |

**Scoring:** at R2a–R2d's close, or at 2 vir heads, whichever comes first. **What would show this file wrong:** a row edited after
the first proof file of this row is committed, or a bound typed rather than read from T's interpreter.
