# PREDICTIONS-STEPS-CRC32: how soon zlib's crc32_z returns (STATUS-vir row 992)

Written 2026-12-19, before any Lean of this row was written and before any cost was evaluated. The two numbers in NS6 were worked out by hand from the
text of the term (`TL_crc32_cv.lean`) and the cost table of `K7.TimeSim`.

## The gap
`crc32_x86_reaches` (row 991) says that the compiled crc32_z reaches its answer after some number of x86 steps. It gives no number, and a number that grows
with the square of the length would satisfy it. Wanted: `a + b * len`, with a and b written out.

## What stands in the way, read in the source first
1. **The fixed-width operations.** `K7.TimeSim` (branch s4-router-time) bounds the machine steps of every code form but `mop`, and every program of this layer is made of them.
   `sim_mop` says `0 < n` and no more. Its parts are 2,032 lines, `s3/S3/SimMop.lean` and `SimChk.lean`.
2. **The turns.** The total triple of row 991 gives no number of turns, and between it and the machine are three simulations, none of which counts.

## The route
1. **The operations need no counted twin.** The contract `OpSim C p q` holds for EVERY program p. Take p to be the operation's own code and nothing else. A run that leaves that code then stops.
   The code has no backward jump, so a run in it that has not stopped has taken at most one step for each instruction. The same run is a run of the whole program. So the bound
   is the length of the code, from the contract as it stands.
2. **The turns are counted on the compiled code, not at the source.** Every loop of these programs is a tail call of one dispatcher, and the label and the remaining length are words of its argument.
   A checker reads the compiled code with an abstract value for each word (unknown; a constant; the length plus a constant; a test on the length) and an interval for the length. It accepts a
   table that gives each label k two numbers, so that a run from label k with length x costs at most `a_k + b_k * x` machine steps. One theorem says that the checker is right; the kernel evaluates
   the checker on the program.
3. Then the machine's run, by `s3_refines_t`'s argument with the operations in it, on the word run that `crc32_cv_compiled` already gives.

`K7.TimeSim` is used as it is, the same file as on s4-router-time: the project gets one more library entry that reads it from `../k7`. No file of a proof is edited.

## Predictions
| id | prediction |
|---|---|
| NS1 | The contract with a bound, `OpSim` with `n ≤ (mopCode C q).length`, is proved for all operations in less than 250 lines, and no lemma of SimMop or SimChk is copied or changed. |
| NS2 | Of the simulation lemmas only `push_tail` and `sim_mop` need a copy with a number. |
| NS3 | The checker and its soundness name no program, and take less than 500 lines. |
| NS4 | The kernel evaluates the checker on crc32_z's code with crc and len left as variables, in less than 60 seconds and 8 GB. |
| NS5 | The theorem has exactly the premises of `crc32_x86_reaches`, and depends on propext, Classical.choice and Quot.sound at most. |
| NS6 | By hand, one trip of the unrolled loop, 8 bytes, costs at most about 2,364 steps. So b, the number for one byte, is between 285 and 310; and a is at most 4,000. |
| NS7 | Measured on the machine code: no run takes more than its number, and from 1,000 bytes on a run takes at least 94 % of it. |
| NS8 | At most 12 runs of Lean to the first green of the last theorem. |

## The controls, named before they are run
| id | the change | must fail in |
|---|---|---|
| NX1 | b is one less, everything else unchanged | the kernel evaluation of the checker, and nowhere else |
| NX2 | the table lets label 4 (the unrolled trip) be entered with 7 bytes left | the same |
| NX3 | a copy of the program in which the tail loop does not count down | the checker refuses it under the same table. That it refuses every table is not claimed |
| NX4 | the price of an operation is one step less | the counted copy of `sim_mop` |

## What would show it wrong
- NS1 needs that the fault address is not inside an operation's code. If that needs a new premise in the theorem, NS5 fails.
- A test that the checker cannot read: then a label's interval is too wide and no table passes.

## Not claimed
A step is one instruction of the Lean model, not a time. The number says nothing about zlib's library function, which clang compiles differently.
