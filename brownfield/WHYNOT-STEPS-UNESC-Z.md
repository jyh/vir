# WHYNOT-STEPS-UNESC-Z: why sudo's unescape loop has no bound in Z from StepsCheckZK as it stands (STATUS-vir row 1032)

Written by the row's executor on 2026-12-20, after PREDICTIONS-STEPS-UNESC-Z.md was sealed at 505baf27. This is the row's done-when
in its second form: a page that says why not, with the counterexample and the log lines it was read from. No claims table and no
checker instance were written, because no table can pass.

*[12-21, row 1034: a checker with such a rule change exists now, StepsCheckZN, and `unesc_x86j_steps_z` is proved with it:
RESULTS-STEPS-Z-PACKED.md. This page is about StepsCheckZK and stands.]*

**In one line.** Row 1017's count is over k packed NUL-terminated strings, and the loop's edge 16 -> 1 steps the index past
each NUL (index +1) and counts one string down (x -1). StepsCheckZK (Brownfield.NSZK, row 1024) can carry that call in two
ways. Z-CALL (i) needs the caller's z low to be at least 2. Z-CALL (ii) needs label 1 to assume ZP nowhere. The input k = 1, with
from a single NUL byte, reaches label 16 with (x, Z) = (1, 1), so the first way is refused. The second way leaves the inner loop
unpaid. So `unesc_x86j_steps_z` cannot come from this checker without a rule change.

## The log lines (logs/bf-1270.log, printed for row 1016; not rebuilt)
- :2471-2474, label 16, both paths: `CALL f=0 to 1`, words `4:w4-1` and `6:w6+1*` (x less 1, the index plus 1).
- :2390-2393, label 1: x ≠ 0 goes to 2, x = 0 to 17 (the only test of word 4: unesc_census.out:6, `x test (w4)`: 2 arms).
- :2398-2401, label 3: the load at the index itself (`idx=w6 base=w10 len=w11`). The byte non-zero goes to 4, zero to 13.
- :2458-2461, :2466-2469: 13 -> 15 -> 16, word 6 unchanged (`6:w6`).

## The counterexample (an input the theorem's premises allow)
k = 1, zs = [0], Lf = 1, and the one byte of from is 0. `Seg fr 1 ff 0 [0]` holds: 0 ≤ 0, 0 < 1, the byte is 0, and NoZr over an
empty range (GreenUnescD6V2.lean:22-24). Take size ≥ 1, so label 13's room test (`w3 - w5 < 1`, w5 = 0) goes to 15. ZP at the
start needs the zero cell's index i + Z - 1 = Z - 1 to be below Lf = 1, so Z = 1. Z-CALL (i) carries Z exactly: the callee's Z is
the caller's less the offset. The run is 0 -> 1 (x = 1) -> 2 -> 3 (byte 0) -> 13 -> 15 -> 16, and nothing on it moves the index,
so it reaches label 16 with (x, Z) = (1, 1). Every table's box at label 16 must hold that state: z low ≤ 1 and x low ≤ 1.
*[12-21, the read's F1: the z half is so only where label 16's claim assumes ZP at x = 1. For the other claims see the read below; the
conclusion is the same.]*

## The rules that refuse (StepsCheckZK.lean)
- Z-CALL (i), `modeI` (:230-238), asks `c.toNat + 1 ≤ max 1 B.yl`. Here c = 1 and B.yl ≤ 1, so it is false.
- Z-CALL (ii), `modeII` (:241), asks `neverZ` (:213-217): label 1's threshold + 1 < label 16's x low ≤ 1. So label 1 assumes ZP
  for no x ≥ 0. ZP does not come back along a call: Z-CALL (i)'s `regionOk` (:206) asks the caller to assume ZP wherever the
  callee does, and Z-CALL (ii) assumes it nowhere. So labels 2, 3 and the inner loop 3 -> 4 -> … -> 12 -> 3 run without Z-LOAD or
  Z-TEST. Then that loop's index +1 at 12 -> 3 either needs z lows that climb without end (Z-CALL (i)), or it resets Z with no
  decrease (Z-CALL (ii)), and its price of up to 19,187 per turn (unesc_census.out:16) is paid by nothing.
- The polarity the cold readers named (`x ≤ zx`, against the loop's `w4 ≠ 0`) is not the refusing rule. With zx = 2^64 (ZP at every
  x, the form row 1024's tables use), Z-CALL (i) still refuses. A flipped polarity would not help either, because one box per label
  holds x = 1 and x ≥ 2 together.

## The model run (probes/steps2/unesc_zk_walk.py, its output unesc_zk_walk.out; committed at 5a6c0215, before the seal)
It walks row 1024's model of the checker (cares_z_walk.py, imported by path) with unescape's words: x 4, index 6, src 10/11,
dst 8/9, the no-dst switch off. Label 18's bare-word test `w12@935`, which cares_z_walk's parser asserts on, is skipped (tail only).
- (A) :4-8: the z lows derived by row 1024's method have no fixpoint: they climb. (B) finds a fixpoint once the edge 16 -> 1 is
  left out of the derivation, so that edge is what makes them climb.
- (B) :53: with the edge 16 -> 1 left out of the derivation, the refused labels are [16] at label 1's z low 0 and 1, and [0, 16]
  from 2 to 6. Label 0 can give only Z ≥ 1 (Z-KNOWN).
- (D) :96: raising label 16's z low to what the call asks pulls label 1's up with it (2 -> 2, 3 -> 3, …), and 16 is still refused.
- (C) :97-99: with ZP nowhere on the loop, nothing is refused structurally, but no least a exists. It is still growing on every loop
  label between rounds 30 and 60.

## In Lean (Brownfield/UnescZWhyNot.lean)
The two refusing rules and a witness, stated for every claim and box. The witness shows it is the z low that refuses, not the
instance.

| theorem | what it says | build |
|---|---|---|
| `zcall_i_refuses` | for every e, zx, ws with `ioff false (avZ ws e.pi) = some 1` and every box with `B.yl ≤ 1`: `modeI … = false` | bf-2001 EXIT=0; axioms [propext, Quot.sound] at bf-2002 |
| `zcall_ii_refuses` | x passed as `.lin c` with `(0 - c).toNat = 1`, a box with `B.xl ≤ 1`, a threshold `0 ≤ ezx`: `neverZ … = false` | bf-2001; [propext, Quot.sound] at bf-2002 |
| `zcall_i_two` | the same call shape (index +1, src and dst words in place) on a box with z low 2: `modeI … = true` | bf-2001; [propext] at bf-2002 |

bf-2001: `saltbuild EXIT=0`, 0 errors in both orders, peak footprint UNMEASURED (the guard's output file is empty: its session
ended with the build's). bf-2002 is the same file plus three `#print axioms` lines: EXIT=0, `saltbuild COUNTS err=0`, 0 in both
orders, 3 warnings from this file (a fallback tactic that never ran), peak 0.20 GB (footprint_guard_all, 1 process watched).
The theorems say nothing about the counterexample run itself: that it reaches label 16 with (x, Z) = (1, 1) is read off the log
above, not proved in Lean.

## The predictions, scored
| | prediction | verdict | evidence |
|---|---|---|---|
| UZ1 | `zcall_i_refuses` | **HOLDS** | bf-2001 EXIT=0; [propext, Quot.sound] |
| UZ2 | `zcall_ii_refuses` | **HOLDS** | bf-2001 EXIT=0; [propext, Quot.sound] |
| UZ3 | `zcall_i_two`, the witness at z low 2 | **HOLDS** | bf-2001 EXIT=0; [propext] |
| UZ4 | green at its first build, 0 errors in both orders, at most the three axioms | **HOLDS, read in two builds** | the EXIT and the errors at bf-2001. bf-2001 printed no axioms, so they were read at bf-2002 (the file plus three print lines) |
| UZ5 | at most 2 builds | **HOLDS** | 2: bf-2001, bf-2002 |

5 of 5 hold. The proof of UZ1 carries a fallback (`first | … | simp [h2]`) that Lean reports as never run. It was left in place
so that the proofs stay the ones bf-2001 checked. The committed file is bf-2002's (file_sha256 0058e937de2b090b in its log's line 1).

## The non-author read (2026-12-21, the vir seat): HOLDS WITH ONE CORRECTION, taken
**What was checked.** The model run again from its committed inputs: byte-equal, 99 lines. The cited lines of bf-1270.log. The file hash in
bf-2002's first line against the committed file. The premises of `unesc_x86j_steps` (X86UjSteps.lean:72-90): they admit k = 1, zs = [0],
Lf = 1. The two theorems against the checker's text.

**F1 (LOW, missing cases).** A box's z low binds only where the claim assumes ZP. A table whose claim at label 16 assumes ZP at x = 0 only
may take z low 2 there, and Z-CALL (i) then accepts the call 16 -> 1 (`call_16_1_free`). A claim may also name a word other than word 4 as
x. `zcall_i_refuses` and `zcall_ii_refuses` say nothing about those tables. The conclusion holds all the same:

| theorem (Brownfield/UnescZRead.lean) | what it says | axioms (bf-1339, EXIT=0) |
|---|---|---|
| `nowhere_start` | a call that passes the index plus 1, from a box that holds the run's x and, if the claim assumes ZP at that x, has z low ≤ 1: if X-CALL and Z-CALL accept it, the callee's claim does not assume ZP at the x it is passed | [propext, Quot.sound] |
| `nowhere_step` | any call: if the caller's claim does not assume ZP at the run's x and the call is accepted, neither does the callee's | [propext, Quot.sound] |
| `call_16_1` | the case x = word 4: the callee's threshold is below 0 | [propext, Quot.sound] |
| `call_16_1_free` | the missing case is not empty: caller threshold 0, callee threshold -1, z low 2, accepted | [propext] |

UR1 to UR6 (addenda 1 and 2 of the predictions, each pinned before its build) HOLD: two builds, bf-1338 and bf-1339, both green, 0 errors.

**The whole argument, on one run.** Take k = 2 and from = NUL, 'a', NUL (zs = [0, 2], Lf = 3), with room for the output. After the first NUL
the run is at label 16 with Z = 1. By `nowhere_start`, label 1's claim does not assume ZP at the x it is passed. By `nowhere_step`, neither
does any claim on the way on: 1 -> 2 -> 3, then one turn 3 -> 4 -> 10 -> 12 -> 3 for the 'a'. Z-LOAD and Z-KNOWN need the whole box under
the threshold, and these boxes hold the run's x above it, so no test raises a z low on that turn.
**What is left is NOT proved in Lean.** An accepted call, by either way of Z-CALL, says: the price so far, plus the callee's claim at the x it
is passed and at its own box's z low, is at most the caller's claim at its x and its z low (in way (i), because the callee's z low is at
most the caller's less the step, and r_z ≥ 0). The words that change on the inner loop are 5 and 6, and both only grow (read off every edge
in bf-1270.log); X-CALL refuses an x that grows, so x is the same at both ends of the turn. Added up round the turn, its price would be at
most 0. It is not. The model's part (C) sees the same: no refused path, and no least a.

## What it would take (next step, not done here)
The edge needs a Z-CALL that is allowed to let Z reach 0 when the callee's x is outside its ZP region, with ZP assumed where
x ≥ 1 (the opposite polarity). Or the measure could be the distance to the k-th NUL with the check taken per corner, so that
x = 1 (the last NUL, Z = 1 -> 0, ZP dropped at x = 0) and x ≥ 2 (Z ≥ 2) are judged apart. Either is a new checker item, priced
and red first, in the manner of PRICE-STEPS-Z-K. The counterexample above is the input whose state any such rule must admit.
