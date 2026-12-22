# RESULTS — given 328 and 192 bytes of its two stacks, the compiled DEFLATE never runs out of room

The predictions are `PREDICTIONS-S4-DEFLATE-ROOM.md`, pinned at 3d1539df before any Lean of this row was written; its addendum is pinned at
9da8cfd5, before the native runs. This page scores them. Nothing proved is edited.

**In one line:** in the x86 model, at the test's addresses, for every input and output limit below 2^32, with at least 328 bytes of ENV
and 192 of STACK, the compiled DEFLATE program comes back to its loop head with the answer of the Lean DEFLATE specification in memory, and it
never leaves the loop. The clause "or it stops out of room" is gone.

## What is proved
The premises are `deflate_at`'s: every byte string below 2^32 bytes, every OUTMAX below 2^32, both readings, any instruction lengths from 1 to
15 bytes, any machine in `AtHead` on the layout of `run.c`. New are the floors of the two rooms, 328 bytes of ENV and 192 of STACK. The upper ends are
`run.c`'s, as before: 65,520 and 65,528.

| theorem | what it says |
|---|---|
| `S4D.deflate_room` | for every N there is a step n ≥ N at which the machine is at H, not stopped, with the specification's answer in memory |
| `S4D.never_out` | at no step is the machine at X, where the loop leaves to with every status but DONE |
| `S4D.oneA_room`, `S4D.badType_room` | closed instances in the least rooms, 328 and 192: 4b 04 00 gives the one byte 61, and 07 is rejected |
| `K7.deflate_x86_room` | the same at any layout that meets the premises: for every k, the machine is at the loop head again after k steps of DEFLATE's iteration or more, with its memory related to the k-th store |
| `K7.safe_static`, `K7.safe_run` | generic, they name no program: the room of code that makes no call into the table, and of a call that is run |

`never_out` excludes the statuses FAULT, OVF and RES at once. FAULT and OVF were excluded before.

## Why the proof is small
Addendum 9 of `compiler/DECLARATIONS-DRIVER.md` priced it as an invariant on the depth of calls over every mode of the program. It is less, for three reasons.
- **The program calls a function in one mode only.** The main code has 28 modes. In 27 of them, and at the fixed points, it makes no call into the
  table of functions, so its room is a static measure of the code: 41 words and 1 frame.
- **The 28th mode makes one call**, to find a bit of a byte. There are 2,048 arguments, 256 bytes and 8 bit positions, and that they are in range
  was proved already, as a part of the safety of DEFLATE's source program.
- **That call touches no memory**, so its run depends on nothing else. The kernel runs all 2,048 of them, 254,976 word steps. The deepest takes 25 words and 9 frames.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| NR1 | green, on the three standard axioms | **HOLDS** | run s4d-007, `saltbuild EXIT=0`: the axioms of 22 theorems printed, none outside propext, Classical.choice, Quot.sound |
| NR2 | no premise added; the floors are 328 and 192 | **HOLDS** | the statements are the pinned ones |
| NR3 | the kernel checks the 2,048 runs in one go, in less than five minutes, with no axiom for native code | **HOLDS** | 80 seconds for the file, but 22 GB of memory, so the file now has them in eight statements: 74 seconds, 7 GB |
| NR4 | no invariant beyond `K5.reach_inv`'s | **HOLDS** | it uses the mode's range and the two counters' |
| NR5 | at most 15 builds to the first green of the last theorem | **HOLDS** | 6 |
| NR6 | native, at 328 and 192: every run equal to the run at full room | **HOLDS** | 980 of 980 |
| NR7 | native, at 240 and 176: the same | **HOLDS** | 980 of 980 |
| NR8 | native, STACK 168: every run leaves with RES | **HOLDS** | 980 of 980 |
| NR9 | native, ENV 232: some leave with RES, and the others are equal | **HOLDS** | 394 with RES, 586 equal |

NR6 to NR9 are tests: `rooms.py`, table `S4-DEFLATE-ROOMS.tsv`, under Rosetta 2 and on an Intel Xeon 6973P-C (the job `s4-hardware.yml`, run
50486747380 at 5b19168b), where the table is byte-equal. "Equal" is in verdict, length, reason, the bytes of each room that
were written, and the hash of the output. So on these streams 240 and 176 bytes are exactly what the program needs, and the theorem's floors are 88 and 16 above.

**Run it again:** `K7=… SALTBUILD=… s4/s4-deflate-at.sh NAME WORK` for the theorems, `python3 s4/rooms.py WORK` for the native runs, 20 seconds, and
`K7=… SALTBUILD=… python3 s4/reds_room.py WORK` for the controls.

## The controls
Each is one change to a copy, in `reds_room.py`. The unchanged copies do not fail.

| id | the change | predicted | fails in |
|---|---|---|---|
| NX1 | the floor of ENV is 320 | `deflate_room` | there, and nothing else |
| NX2 | the floor of STACK is 184 | `deflate_room` | there, and nothing else |
| NX3 | the runs may use 8 frames | `bit_runs` | `bits0`, the part of `bit_runs` for bit 0, is then false: the kernel accepts its negation |
| NX4 | the runs may use 24 words | `bit_runs` | the same |
| NX5 | the runs are checked for the bit indices 0 to 6 only | `step_safe`, not `bit_runs` | not `bit_runs`, but `bit_run`, the lemma that reads one run out of them |
| NX6 | "no call into the table" is asked of the main code whole | the lemma that states that check | `others_noCall` is then false: the kernel accepts its negation |
| NX7 | `runC` does not test the bounds | `safe_run` | there, and nothing else |

NX5 was predicted one lemma too late: `bit_run` did not exist when the page was pinned.

## What went wrong on the way
- The first two runs of the controls were stopped at 22 GB of memory. An equation that the kernel finds false takes a slow comparison, and it had not
  ended after two minutes. So NX3, NX4 and NX6 prove the negation, which is quick, and says more than a failure does.
- The first green form had the 2,048 runs in one statement, and needed 22 GB of memory to build (run s4d-006). Run s4d-007 is the form with eight.
- The other red builds were one implicit argument, one name, and three arguments that Lean could not infer. None was a fault in a statement.

## Limits
- **It is about the x86 model.** That a processor does what the model does is tested, on 490 streams, and not proved.
- **The theorem says nothing between two visits to the loop head.** The answer is in memory at arbitrarily late visits, and it gives no number of steps.
  *(2026-12-19, later still: `S4D.deflate_time_phases` bounds the steps to a visit with the answer in memory, not the steps between two later visits:
  `RESULTS-S4-DEFLATE-TIME.md`. A read of #173 found that this note had said "bounds it".)*
- **Below the floors nothing is proved, and far enough below them the program does run out**: at 168 bytes of STACK in all 980 runs, at 232 of ENV in 394. At 176 and 240
  it did not in any of the 980 (NR7).
- **328 is not the least ENV.** It is the static measure of the code's worst path, and no stream needed more than 240.
- **The rooms must be where the layout says**: the theorem takes the code, the two stacks, the buffers and the data as regions that do not overlap.
- **"The answer" is this repository's Lean specification of DEFLATE**, `VIRDeflate.run`. That it agrees with zlib is a test (X5, 313 streams; 177 more).
- **It is about the compiler at 859bce8b**, which `k7/` pins; at 2e1bf2ec master's emits the same bytes (`RESULTS-S4-MASTER.md`).
  *(2026-12-19, later: the same theorems are proved over this tree's compiler too: `RESULTS-S4-MASTER-THEOREMS.md`.)*
- Read by a non-author at c062b1f3 (#170); a change to this page after that head is not part of that read. *(Until 2026-12-21 this line said that nobody had.)*
