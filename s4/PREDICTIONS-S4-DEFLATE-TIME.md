# PREDICTIONS — a running time for the compiled DEFLATE

Pinned 2026-12-19, off d6ccc722, before any line of the Lean files named below is written or elaborated.

**Why.** `S4D.deflate_room` (s4/DeflateAt.lean) says that the x86 model is at the loop head with the specification's answer in its memory after *some*
number of machine steps. It gives no bound on that number. This row tries to prove one.

Nothing proved is edited. No file of `compiler/`, `s3/`, `k5/` or `deflate/` changes.

## What was known when this was pinned
**Read in the sources. Nothing was built or evaluated.**
- **The number of iterations is bounded already.** `VIRDeflate.Step.iter_reach`, with `stepSafe` and `Φ_nonneg`, gives an iteration j ≤ `Nbound n OUTMAX` + 1
  at which the mode is DONE or REJECT, and `Nbound n om` = 4096 · (2048 + 8 n + om). What is missing is the machine steps of one iteration.
- **The simulation hides its counts, it does not lack them.** `S3.sim_step` says "for some n > 0". Every proof under it gives n as an explicit sum, and
  closes `0 < n` by `omega`. A count by script of the lemmas about `runP` in `Sim3`, `SimApp`, `SimLet`, `SimRet` and `Step3`, up to `sim_step`: 20 state their
  count already, and 16 do not, `sim_step` among them.
- A pending frame's return copies its words in a loop of 6 instructions per word. The call into the table compares the label with each entry in turn.
  Everything else in a word step is straight code.

## The design
Three new files in `k7/K7/`, and a section added at the end of `s4/DeflateAt.lean`.

1. **`TimeSim.lean`**: the lemmas of `s3/S3/` whose count is hidden, with the bound in the statement. Their text is taken from `s3/S3/` by a script
   (`k7/tools/mk_timesim.py`) that makes anchored replacements and counts them. The bound of a word step is a function of its code alone: `scost`.
2. **`TimeRun.lean`**, generic, names no program. A word run has a cost, the sum of `scost` over its steps, and a machine run that matches it takes at most
   that many steps. `tcost` bounds the cost of any run of code that makes no call into the table: the sum along a `let`, the larger arm of an `if`.
   `runT` runs a closed call and adds its cost up, as `runC` does for the room.
3. **`DeflateTime.lean`**: one step of DEFLATE costs at most K, with the 2,048 closed calls checked by the kernel, and the driver's loop carries the sum.

**The code form `mop`** (the fixed-width layer, which this tree's compiler has) is left out: neither program uses it, and its simulation lemma is not copied.

## The theorem at the test's addresses
**`deflate_time`**: with the premises of `deflate_room`, there is an n ≤ K · (`Nbound bs.size om` + 1) at which the machine is at H, not stopped, with the
specification's answer in its memory. K is a number, printed in the statement.

**Not claimed.** Not seconds: it counts the model's steps, one for each instruction. Not the least bound: the 4096 comes from a measure that was made
to prove that the program stops, and it is loose. Nothing about what the program does between two visits to H.

## Predictions
- **TM1.** The theorem is proved in this form, `saltbuild EXIT=0`, on propext, Classical.choice and Quot.sound only, and no premise is added.
- **TM2.** The script's replacements are enough for at least 12 of the 16 lemmas; at most 4 need a line written by hand.
- **TM3.** K is between 1,500 and 5,000, and mode TABLE, with its call, is the mode that needs it.
- **TM4.** The kernel checks the 2,048 costs in eight parts, each in less than 8 GB.
- **TM5.** No more than 15 builds from this pin to the first green of the last theorem, the reds not counted.
- **TM6.** On real x86-64, over the 490 streams, no iteration of the loop takes more than K instructions, and the longest takes at least 70 % of K.
- **TM7.** On the same runs the whole count is at least 100 times smaller than the theorem's bound.

## Controls
Each is one change to a scratch copy. Predicted is the first declaration that fails.

| id | the change | fails in |
|---|---|---|
| TX1 | K is one less than the number that the last proof uses | `deflate_x86_time`, or the lemma that states K |
| TX2 | the cost of a word copied at a return is 5, not 6 | `loop_run_t` |
| TX3 | the cost of an `if` is 1 less | `sim_ite_t` |
| TX4 | `tcost` takes the smaller arm of an `if` | `tcost_step` |
| TX5 | the closed calls may cost one less than the largest does | the part of the 2,048 that holds the largest |

If a step of the design cannot be proved, that step is the finding, and the results page will name it.
