# STATUS-vir row 513: BF5 over T's LAYER term — scored at G2's close (PREDICTIONS-TL-GREEN G1–G4)

Scored 2026-11-30 by the 112th vir head on local branch `brownfield-layer`. The predictions (7454f78) were committed before any
proof of this row. The writer is also the builder. **A non-author read is OWED.**

## What is proved (kernel-checked; each reads `[propext, Classical.choice, Quot.sound]`)
- `mop_at` (Mop.lean): ONE `OpTriple` for every layer operator.
- Six bricks (TLOps.lean), one per operator of the loop: `cmp_slt32`, `addNsw32`, `sext32_64`, `toIntS64`, `zext8_32`, `toIntU8`.
- `loopL` (TLGreen.lean): the trip-count induction over the layer term, with 14 layer steps per iteration.
- `greenL` and `greenL_s1` (TLGreen2.lean): BF5 over `raiseT (tl_sum_copy p n)`, from its own `ofInt` entry.
  - The contract is BF5's (`src` a live region of L ≥ min n 16 cells in 0..255), with n an i32.
  - The answer is the `bits 32` of the clamped sum, and the store is `src`'s region.
  - The n < 0 case is the loop's immediate exit (`loopL_exit2`).
  - It is carried to S1 by `s1_refines`, partial correctness as `Triple` is, exactly as Green.lean's `green_s1`.

## Scores
| id | measured | verdict |
|---|---|---|
| G1 | `mop_at` is one lemma for every `q`. bf-030 was red only on a convenience form (removed), and bf-031 green: **2 builds**. | **HOLDS** |
| G2 | BF5 over TL_sum_copy is closed at bf-044. The bf logs after `mop_at` run bf-032 to bf-044: **13 builds**, including the three bisect builds (bf-035, 036, 037). | **HOLDS** (13 ≤ 25) |
| G3 | `addNsw32` is applied at exactly 2 sites, both in `loopL`: the sum (bounded by 255 per cell and ≤ 16 cells) and the counter (i ≤ 16). | **HOLDS** |
| G4 | The refutation over TL_plant_R1 was not attempted before G2's close, which is the scoring point. | **UNREACHED** |

## Findings
1. **The kernel wall, and the passage through it** (bf-034 to bf-040).
   - `exact <brick>` against a goal of the form `(some l).bind q.apply = …` made the KERNEL unfold `MOp.apply` on symbolic BitVecs,
     and it failed with "(kernel) deep recursion detected", while the elaborator was content.
   - It was bisected with `sorry` in three builds, and no bisect state was committed.
   - Rewriting `Option.bind_some` first makes the goal syntactically the brick's, and the kernel then checks it by name.
   - That is the one idiom every later layer step uses.
2. **Heartbeats are per declaration.** 14 layer steps per iteration outgrew Green.lean's 4M budget: bf-041 timed out at the 4→5
   app. `loopL` takes 50M, and its elaboration is about 12 min. TLGreen2 is kept apart so that `loopL` is not re-elaborated.
3. **No Mathlib and no `bv_decide`.** The bricks use core lemmas only (`toInt_ofInt`, `Int.bmod_eq_of_le`,
   `toInt_signExtend`, `toNat_ofInt`, `ofInt_add`).

## What this does NOT claim
- Termination: `Triple` is partial correctness, as for the spike.
- Anything about plant_R1 or plant_R2 under the layer term (G4 is unreached).
- That Green.lean's int-term proof and this one prove the same theorem. The answers differ in type: `int` there, `bits 32` here.
