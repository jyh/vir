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
1. *(Corrected in Addendum 1, F1: the last sentence holds of what a refutation certifies, not of lines.)* **The fault is at the
   symptom line in BOTH modes, and the dual cannot tell the line of the cause.** The refutation says that no
   triple exists. Its witness names the store at buf[16], which is plant_R2's line 6. The plant itself is the clamp at line 4.
   This is BF9's limit, now carried to the layer term: a refutation localises the FAULT, never the defect.
2. **The layer adds steps, not difficulty.** T's interpreter counts the layer run as longer to the fault: 121 more steps for R2
   (590 against 469) and 117 more for R1 (G4: 585 against 468). Elaboration stays in seconds. R2Refute.lean built in 2.6 s, and
   TLRefute.lean in 2.8 s.

## What this does NOT claim
- Any input but this row's: n = 17, L = 17, cells 0.
- Termination (`Triple` is partial correctness), or anything about the poison mode for R2.

## Addendum 1 (2026-11-30, the 113th vir head): evidence's non-author read
evidence read f049d29 → 6829eab from git objects (record seat brief of read 514 at d039de5ddb;
bus @118,017,352). Its verdict is **CONCUR**: R2a–R2f HOLD. What it checked:
- Custody: by the build_header hashes, bf-047 audited 27d52af's red file and bf-048 built c4d106f.
- R2e: two errors, counted in both orders, and the controls clean.
- `green_false_R2` is `green`'s statement hypothesis for hypothesis, with no i32 hypotheses because `green` has none.
- R2c's store is buf[16]. T's layer terms for sum_copy and plant_R2 differ in 2 of 2,032 tokens (the clamp's 16 → 17).

- **F1 (LOW), taken.** Finding 1's last sentence is true of what a refutation CERTIFIES, which is the fault. Read as a statement about
  LINES it is false, and row 513 contradicts it: plant_R1's defect (`i <= n`) and its fault (the load of src[16]) are both line 6.
  Read Finding 1's last sentence as: **"a refutation localises the fault. Whether that is the defect's line depends on the plant
  (R2: fault line 6, defect line 4; R1: both line 6)."**
- The census for copies of the old sentence found this file and STATUS-vir row 514. The row is corrected in the same act.
