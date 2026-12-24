# RESULTS-OVERFLOW: the code without bounds checks does not look at a length: a call with a buffer that is too short runs like the call with one that is long enough, where the cells behind the buffer are the caller's own (row 1111; parts 1 and 2 of PRICE-OVERFLOW.md)

Scored 2026-12-22 by the 339th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-OVERFLOW (15f62923). Four Lean runs, bf-1503 to bf-1506.
The programs are the name writer cut out of c-ares 1.11.0 and the packed loop of sudo 1.9.5p1, both public and long repaired; nothing here goes beyond the functions and their buffers.

**In one sentence** (`blind_x86`, `Brownfield/LenBlind.lean`, which names no program): take two calls of one program that differ in lengths only, let the word machine run the one with the longer lengths to its end, in room and without a fault, **and let every cell below the longer lengths be the caller's own, apart from the program's stack, environment and work cells**; if a Boolean reading of the program says that no length reaches a value, then the x86 code WITHOUT bounds checks, called with the shorter lengths, comes to its caller too, with the same memory.
**And the reading says yes** (`Brownfield/S2B/LenSigs.lean`, by the kernel) for the c-ares writer, and for sudo's packed loop for every size and count.

**This says nothing yet of what the two programs write.** That is the older theorems' part, for the longer call; to put the two together is part 3 of the price, for c-ares (done since, *row 1112*: `RESULTS-CARES-SHORT.md`), and part 4, for sudo.

## How
- **Shapes.** Each word of an environment is a length, a known constant or any other word. `RelL`: two environments that are equal but for lengths.
- **The reading** (`shC`, `okT`): a length may be moved, passed, returned and packed in a sum. It may not go into arithmetic, `bnot`, a layer operator, an index, a stored value, an address, a condition, a tag or a label. What each label is called with, and what it gives, is a signature that is given and checked, not found.
- **One step** (`step_tw`): where the word machine, which compares each index with the length, goes on from the longer call's state, the machine without the bound (`stepU`, row 1104) goes on from the shorter call's, and the two stay equal but for lengths, with one memory.
- **What x86 needs** (`stepU_ok`, `room_tw`): a load and a store need a LIVE address. In the longer call the index is below the length, so its address is live; it is the same address in the shorter call. Room is counted in words and frames, and they are as many in both.
- **The run** (`blind_run`), by the steps of the longer call's; `blind_x86` starts it at the driver's call.

## Scores
| id | verdict | measured |
|---|---|---|
| OV1 | **HOLDS** | bf-1503 `saltbuild EXIT=0` |
| OV2 | **HOLDS** | the same build |
| OV3 | **HOLDS** | the first build; 4.9 seconds for the file; on propext, Classical.choice and Quot.sound; no limit raised |
| OV4 | **HOLDS** | bf-1505 `saltbuild EXIT=0`, the four readings on propext alone; for sudo's loop for every size and count, which was not pinned. The signatures are bf-1504's |
| OV5 | **HOLDS** | bf-1506 `saltbuild EXIT=1`, three errors, at 29, 91 and 122 as written there: a length that passes for a value leaves `x = y` unproved; with the bound back in the step, the load and the store of the shorter call ask whether the index is below the SHORTER length, which nobody knows |
| OV6 | **HOLDS** | the files are new |

3 to 6 Lean runs were pinned. It took 4.

## What it is not
- **Nothing of an overflow that reaches the program's own stack, a return address among them, its environment or its work cells.** The layout keeps these apart from the live cells (`Lay3.Ok`), and `StepOk` asks at each load and store that every cell below the pointer's longer length is live (`CapLive`). (*Row 1110:* the title and the one sentence above had left this out.)
- **Do its premises hold together for two calls with unequal lengths?** Yes, since *row 1112*: `wvu_closed_short` puts a call through it with the lengths 1 and 3 (`RESULTS-CARES-SHORT.md`). Until then no example had shown it.
- **No theorem on a program's overflow for every input** is on this page. (*Row 1112:* for the c-ares writer there is one now, `wvu_ran`, `RESULTS-CARES-SHORT.md`; for sudo's loop there is none yet.) `cve_2016_5180_pair` and the two pairs for sudo have closed calls.
- The premises on the longer call's run (`StepOk` at each state, room, no fault, no overflow) are asked and not proved here. The compiler's older theorems prove them for a call that they run.
- A call in which the cells behind the buffer are part of another argument: `blind_x86` names no regions and does not forbid it, but the older theorems, which are to give the longer call's run, do, for there the longer call would have two regions on one place. (*Row 1110:* this had been said of `blind_x86` itself.)
- "The same memory" is the word machine's; `R3` ties it to the machine's cells where the layout calls them live.

*Read by the 340th vir head, who did not write it (row 1110): one MEDIUM, the premise that the one sentence lacked, and two LOW, all corrected above; no theorem and no score changes.*
