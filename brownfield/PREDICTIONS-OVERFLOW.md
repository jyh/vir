# PREDICTIONS-OVERFLOW: what the code WITHOUT bounds checks writes behind a buffer that is too short, for every input (row 1111; parts 1 and 2 of PRICE-OVERFLOW.md)

Pinned 2026-12-22 by the 339th vir head, before the first build of what it speaks of. Part 0 answered yes (`PRICE-OVERFLOW.md`, its last section). The programs are the c-ares 1.11.0 name writer and the packed loop of sudo 1.9.5p1, both public and long repaired; nothing here goes beyond the functions and their buffers.

**The way.** Two calls of one program that differ in a length word only: the buffer's own length, and a longer one that has room for all that is written. The older theorems run the longer call to its end. The code without checks does not look at a length, so it runs the shorter call the same way, with the same memory at each step. What the word machine's bound check makes sure of in the longer call, that each address is live, is all that the x86 code needs in the shorter one.

| id | prediction |
|---|---|
| OV1 | `Brownfield/LenBlind.lean`, which names no program: a Boolean reading of the word code (`shC`, `okT`; part 0's, with a given signature for each label in the place of the joining), and `step_tw`: where the word machine goes on from the longer call's state, `stepU` goes on from the shorter one's, and the two stay equal but for lengths. |
| OV2 | In the same file `blind_x86`: from a machine that calls the program without checks with the SHORT length, the x86 code comes to its end with the memory of the longer call's word run. Asked of the longer run: `StepOk` at each state, room, no fault, no overflow. |
| OV3 | Green in at most four builds, on propext, Classical.choice and Quot.sound at most, no heartbeat limit raised. |
| OV4 | `okT` says yes, by the kernel, for both programs, with the signatures that part 0's joining finds. |
| OV5 | Reds, in one file, each line written there before the run: the reading that lets a length into arithmetic (`isVal .len` true), refused at `relW_val`; `step_tw` for `stepW` in the place of `stepU`, refused at a load or a store, where the short length is asked. |
| OV6 | No Lean file that was there is edited. |

**Price:** 3 to 6 Lean runs; a stop at 8.
**What would show it wrong:** a premise on the longer run that the older theorems do not give (`StepOk` comes from `StepSem` and `NeedOk`, `ResWhy` from `roomy_noRes`, both used by them now); a store that reads its value from a length after all.
**What it will not say:** what the two programs write. That is part 3, for c-ares, and part 4, for sudo, with the older theorems' texts; and a buffer with the name right behind it stays outside.
