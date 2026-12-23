# Row 709 step 3 (PREDICTIONS-CARES-REFUTE CR7): the three reds, pinned to their lines AFTER the green (bf-362) and BEFORE any run

Each mutant is Brownfield/RefuteCares.lean at the green (bf-362, 7be9b1d) with ONE line changed (`diff` shows one line), written
by a script whose anchor must occur exactly once (the session's mk_refute_reds.py; it printed each changed line and the line of
that declaration's `decide`), and built as an audit (`PRIO=P2 ./logged-build.sh bf-NNN attempts/CaresRefMutX.lean`). The
author's expectation, written before the run:

| red | the line | expected |
|---|---|---|
| A | p1C :46, `stuckAt bC.length 2` → `stuckAt bC.length 3` (CR7 (a), the stuck index moved) | **ONE error, at :47** (p1C's `decide`): the run sticks at q0[2], so `stuckLoadAt 3 3` is false. |
| B | roomsC :52, the count's value `LqC` → `(LqC + 1)` (CR7 (b), the count claimed one more) | **ONE error, at :54** (roomsC's `decide`): p1's count term returns 2, not 3. |
| C | controlsC :61, p1's writer in a room of NeedC claimed to return NeedC → p1's writer in p1's room (`wst bC LqC`) claimed to finish (`doneB`) (CR7 (c)) | **ONE error, at :62** (controlsC's `decide`): that run sticks. |

**0 errors in any other declaration**, in each: p1_refuted and room0_false_p1 use p1C only through `stuckB` (the `.1` of the
conjunction), which red A leaves true; nothing uses roomsC or controlsC.

**The axiom lines (derived from who uses what, written before the run):** each errored declaration is added with `sorryAx`, so
its `#print axioms` line names `sorryAx`, and so does every declaration that uses it: in A, p1C, p1_refuted and room0_false_p1
(3 lines); in B, roomsC (1); in C, controlsC (1). Every other line reads `[propext, Classical.choice, Quot.sound]`.

**How CR7's words map to these lines.** (a) is CR1's run with the index moved; (b) is CR2's count claimed LqC + 1; (c) is CR7's
"the control's room claimed short": CR3's second control (p1's writer in a room of NeedC) with its room set to LqC and its claim
weakened to CR7's `doneB` (finished, any value), in one line.
