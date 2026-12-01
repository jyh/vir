# STATUS-vir row 514: plant_R2's DUAL in both modes — scored at R2a–R2d's close (PREDICTIONS-R2-DUAL R2a–R2f)

Scored 2026-11-30 by the 113th vir head on local branch `brownfield-layer`. The predictions (f049d29) were committed before any
proof of this row, and before T's interpreter was run on its input. The writer is also the builder. **A non-author read is OWED.**

## The order of acts (git)
1. f049d29: PREDICTIONS-R2-DUAL.
2. T's interpreter on the row's input: n = 17, `src` 17 cells of 0s at base 0, the store that `alloc 17` makes from the empty store.
   - Int mode: plant_R2 sticks at step 469 (store index fault p=17 i=16). That reproduces the spike's 469. sum_copy is done with 0
     at step 474.
   - Layer mode: plant_R2 sticks at step 590 (the same fault), and sum_copy is done with `bits 32` 0 at step 589.
3. 27d52af: attempts/R2RefuteMut.lean, whose header declares the bound 700 and the red. It was committed before its build.
4. bf-047 (`saltbuild EXIT=1`), the red. Then c4d106f: Brownfield/R2Refute.lean. Then bf-048 (`saltbuild EXIT=0`).

## What is proved (bf-048; each reads `[propext, Classical.choice, Quot.sound]`)
- `r2w0` and `r2w0L`: on `wstore17`, the S1 run of T's term for plant_R2 sticks at the STORE whose operands are (cap 17, int 16),
  which is buf[16]. `r2w0` is for the int term and `r2w0L` for the layer term.
- `r2_refuted (Q)`: `¬ Triple (RegionAt 0 17 (fun _ => 0)) (eR2 0 17) Q`.
- `r2_refutedL (Q)`: `¬ Triple (RegionAt 0 17 (fun _ => 0)) (raiseT (tl_plant_R2 0 17)) Q`.
- `green_false_R2` and `greenL_false_R2`: green's and greenL's statements, with plant_R2 in place of sum_copy, are false.

## Scores
| id | measured | verdict |
|---|---|---|
| R2a | `r2_refuted`, bf-048, within the three. | **HOLDS** |
| R2b | `r2_refutedL`, bf-048, within the three. | **HOLDS** |
| R2c | Both witnesses carry `stuckAtStore17_16` by `decide`: the fault is the store buf[16], in both modes. | **HOLDS** |
| R2d | `green_false_R2` and `greenL_false_R2`, bf-048. | **HOLDS** |
| R2e | bf-047 has exactly 2 errors, counted in both orders (the tagged form and plain `grep -c error`). They are at lines 35 and 40, one per mode, and each says `decide` proved the green-term witness FALSE. The controls `greenW17` and `greenW17L` hold. | **HOLDS** |
| R2f | 2 bf builds (bf-047, bf-048), and no `mopR` walk. | **HOLDS** (2 ≤ 4) |

## Findings
1. **The fault is at the symptom line in BOTH modes, and the dual cannot tell the line of the cause.** The refutation says that no
   triple exists. Its witness names the store at buf[16], which is plant_R2's line 6. The plant itself is the clamp at line 4.
   This is BF9's limit, now carried to the layer term: a refutation localises the FAULT, never the defect.
2. **The layer adds steps, not difficulty.** T's interpreter counts the layer run as longer to the fault: 121 more steps for R2
   (590 against 469) and 117 more for R1 (G4: 585 against 468). Elaboration stays in seconds. R2Refute.lean built in 2.6 s, and
   TLRefute.lean in 2.8 s.

## What this does NOT claim
- Any input but this row's: n = 17, L = 17, cells 0.
- Termination (`Triple` is partial correctness), or anything about the poison mode for R2.
