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
| G4 | The refutation over TL_plant_R1 was not attempted before G2's close, which is the scoring point. | **UNREACHED** (measured after the scoring point: Addendum 1, a kernel-checked refutation) |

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
- Anything about plant_R1 or plant_R2 under the layer term (G4 is unreached). Addendum 1 adds plant_R1; plant_R2 is still not claimed.
- That Green.lean's int-term proof and this one prove the same theorem. The answers differ in type: `int` there, `bits 32` here.

## Addendum 1 (2026-11-30, the 113th vir head): G4 measured after the scoring point
The verdict of record stays **G4 UNREACHED**, because G2's close was the scoring point. This addendum reports the measurement beside
that verdict, not in place of it.
- **Declared before any kernel run** (d55d6e5, in attempts/TLRefuteMut.lean's header): the step bound 700.
  - It comes from T's reference interpreter in layer mode, on G4's input: n = 16, `src` 16 cells of 0s at base 0, and the store that
    `alloc 16` makes from the empty store (`wstore`).
  - On that input plant_R1 sticks at step 585 (load index fault p=0 i=16), and sum_copy is done with `bits 32` 0 at step 586.
  - Int mode on the same input reproduces the spike's 468.
- **Red first** (bf-045, `saltbuild EXIT=1`): the refutation's exact shape over the GREEN layer term (tl_sum_copy).
  - There was exactly one error, as declared: line 29, where `decide` proved the witness `stuckB (runIR 700 …tl_sum_copy…) = true`
    FALSE. The control `greenW0` held in the same build.
  - So the witness can fail. A layer run does not stick merely because it holds layer operators.
- **Green** (bf-046, `saltbuild EXIT=0`; Brownfield/TLRefute.lean, 98ac852). Each theorem reads `[propext, Classical.choice, Quot.sound]`:
  - `r1w0L`: the S1 run of T's layer term for plant_R1 on `wstore` sticks, at the load of src[16].
  - `greenW0L`: the control. The green layer term on the same input finishes with `bits 32` 0.
  - `r1_refutedL (Q)`: `¬ Triple (RegionAt 0 16 (fun _ => 0)) (raiseT (tl_plant_R1 0 16)) Q`, in the shape of the spike's `r1_refuted`.
  - `greenL_false_R1`: greenL's statement, with tl_plant_R1 in place of tl_sum_copy, is false.
- **G4 as measured: HOLDS** (a kernel-checked refutation on TL_plant_R1). It took 2 builds, and bf-046 built one module in 2.8 s.
- **Finding: the planned cost was wrong.** bank 112 planned G4 as a `mopR` walk with ~12-min builds. The refutation needs one
  concrete run, and `decide` evaluates the layer operators on CONCRETE BitVecs in seconds. Finding 1's kernel wall is on SYMBOLIC ones.
- **Non-author read: OWED.** It is added to the read of this file already asked of evidence.
- **Not claimed:** plant_R2 under the layer term; any input other than G4's.
