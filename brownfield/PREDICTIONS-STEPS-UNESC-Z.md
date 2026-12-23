# PREDICTIONS-STEPS-UNESC-Z: can StepsCheckZK bound sudo's unescape loop in Z? (STATUS-vir row 1032)

Sealed before any Lean line of this row. Before it: one MODEL run (probes/steps2/unesc_zk_walk.py over logs/bf-1270.log, its
output unesc_zk_walk.out, both at the commit before this one). What it read is recorded below as READ, not predicted.

## The question the row puts first
Row 1017's theorem is about k packed NUL-terminated strings (`Seg fr Lf ff 0 zs`, k = zs.length, zs ≠ []). The loop's edge
16 -> 1 (bf-1270.log:2471-2474, both paths) passes word 4 less 1 (x, the strings left) and word 6 plus 1 (the index, past a NUL).
The claim: no StepsCheckZK table (Brownfield.NSZK) closes that edge, for any k, so `unesc_x86j_steps_z` cannot be had from this
checker as it stands.

## The argument, from the checker's rules (StepsCheckZK.lean:205-256) and the log
1. The index offset at 16 -> 1 is c = 1. Z-CALL (i) (`modeI`, :230) asks `c + 1 ≤ max 1 B.yl`: the caller's z low at least 2.
2. Z-CALL (ii) (`modeII`, :241) asks `neverZ`: the callee's ZP threshold below the passed x on the whole box. x at 16 is x - 1 at
   label 1, and label 16 is entered with x = 1 (the last string), so label 1 would assume ZP nowhere from x = 0 up; ZP never comes
   back along a call (Z-CALL (i)'s REGION, :206, asks the caller to assume ZP wherever the callee does), so labels 2, 3 and the
   inner loop 3 -> ... -> 12 -> 3 would run with no Z-LOAD and no Z-TEST, and that loop (index +1 at 12 -> 3, no Z decrease without
   them) is not paid for.
3. Under Z-CALL (i) Z is carried exactly (the callee's Z is the caller's less c) from the start. The counterexample input: k = 1,
   zs = [0], Lf = 1, the one byte of from a NUL (Seg holds: 0 ≤ 0, 0 < 1, the byte 0). ZP at the start asks the zero cell's index
   i + Z - 1 = Z - 1 to be below Lf = 1, so Z = 1. The run: 0 -> 1 (x = 1) -> 2 -> 3 (the load at index 0 reads 0: the zero arm,
   bf-1270.log:2400) -> 13 -> 15 -> 16, with nothing between that changes the index, so it reaches 16 with (x, Z) = (1, 1). Label
   16's box must hold it, so its z low is at most 1, and step 1 refuses the call.
4. The polarity the readers named (`x ≤ zx`) is not what refuses: with zx = 2^64 (ZP at every x, as row 1024's tables have it)
   step 1 still refuses. Flipping the polarity would not help either while one box per label holds x = 1 and x ≥ 2 together.

## READ before the seal (the model run, unesc_zk_walk.out)
- (A) the z lows derived as row 1024's walk derives them have no fixpoint: they climb.
- (B) with the edge 16 -> 1 left out of the derivation, every path but label 16's passes the structure checks; label 16's two
  paths are refused by Z-CALL (i) (needs z low ≥ 2) at every forced z low of label 1 from 0 to 6, and label 0's call too from 2 up.
- (C) with ZP nowhere on the loop (Z-CALL (ii) at 16 -> 1), no least a exists: it still grows on every loop label between rounds
  30 and 60.

## Predictions (for the one Lean file of this row, Brownfield/UnescZWhyNot.lean, not yet written)
| | prediction | wrong if |
|---|---|---|
| UZ1 | `zcall_i_refuses`: for every claim e, zx, words ws with `ioff false (avZ ws e.pi) = some 1` and a box with `B.yl ≤ 1`, `modeI … = false` | the build refuses it, or it needs an axiom besides the three standard ones |
| UZ2 | `zcall_ii_refuses`: for x passed as `.lin c` with `(0 - c).toNat = 1`, a box with `B.xl ≤ 1` and a threshold `0 ≤ ezx`, `neverZ … = false` | as UZ1 |
| UZ3 | the witness `zcall_i_two`: a concrete claim and box with `B.yl = 2`, the same c = 1, where `modeI … = true` (so UZ1's hypothesis is what refuses, not the instance) | the build refuses it |
| UZ4 | the file is green at its first build, `saltbuild EXIT=0`, 0 errors in both orders; axioms at most propext, Classical.choice, Quot.sound | EXIT ≠ 0 at the first build |
| UZ5 | at most 2 builds in this row | a third |

A failure of UZ1 to UZ3 by a proof that does not go through is NOT evidence against the argument: it is a proof-script miss, and
the result page says which.

## Addendum 1 (2026-12-21, the row's non-author reader), pinned before any build of Brownfield/UnescZRead.lean
**What the read found.** WHYNOT-STEPS-UNESC-Z says "Every table's box at label 16 must hold that state: z low ≤ 1 and x low ≤ 1".
The z half holds only for a claim that assumes ZP at x = 1. A claim that does not (threshold below 1) may give label 16 any z low, and
then Z-CALL (i) is not refused by `c + 1 ≤ max 1 B.yl`. The page's two theorems do not cover that table. The conclusion should still
hold: Z-CALL (i)'s REGION test then makes label 1 assume ZP nowhere, which is the page's second case.

| | prediction | wrong if |
|---|---|---|
| UR1 | `call_16_1`: for every claim and threshold, words that pass x less 1 and the index plus 1, and a box with x low ≤ 1 ≤ x high, and z low ≤ 1 if the caller assumes ZP at x = 1: if Z-CALL (i) or (ii) accepts, the callee's threshold is below 0 | the build refuses it for a reason other than the proof script |
| UR2 | `call_16_1_free`: Z-CALL (i) accepts such a call at caller threshold 0, callee threshold -1, z low 2 (so the missing case is not empty) | `decide` refuses it |
| UR3 | both are green at the first build, 0 errors in both orders, axioms at most propext, Classical.choice, Quot.sound | EXIT ≠ 0 at the first build |

Seen before the pin: vir-agy's file and logs, StepsCheckZK.lean, and the model run again (byte-equal to the committed output). A first draft
of UR2 had both thresholds at -1; REGION refuses that by arithmetic (-1 + 1 ≤ -1 is false), found by reading, not by a build.

## Addendum 2 (2026-12-21, the same reader), pinned before the build that holds these two
`call_16_1` (UR1) fixes the measured word: x is passed as x less 1, so it is word 4. A claim may name another word as x (one the edge does
not change, or a constant), and UR1 says nothing about that table. Two theorems in UnescZRead.lean, for any claim, words and box:

| | prediction | wrong if |
|---|---|---|
| UR4 | `nowhere_step`: if the caller's claim does not assume ZP at the run's x (X in the box, threshold below X) and the call is accepted (X-CALL, and Z-CALL (i) or (ii)), then the callee's does not assume it at the x it is passed | the build refuses it for a reason other than the proof script |
| UR5 | `nowhere_start`: the same conclusion for a call that passes the index plus 1, where the caller may assume ZP at X but then its box's z low is at most 1 | as UR4 |
| UR6 | the file is green at this one build, 0 errors in both orders, axioms at most propext, Classical.choice, Quot.sound | EXIT ≠ 0 |
