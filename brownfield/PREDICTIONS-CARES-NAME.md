# PREDICTIONS-CARES-NAME: the name is as it was when the checked c-ares writer ends in FAULT (row 1085)

Written 2026-12-22 by the 331st vir head, on local branch `brownfield-p1dom`, before any build of the files below. Price and design: `PRICE-CARES-NAME.md`, 4 to 5 builds; the row stops at 6, and after the third build of step 1.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**Why.** `wvc_ran` says at a FAULT that the cells around the buffer are as they were, and nothing of the name. In the runs it was untouched on 20,244 of 20,244. A run cannot show it: a cell that is written and put back does not show in the end state.

## The objects
1. `Brownfield/ReadOnly.lean`, which names no program. A reading of a code (`ck`, a Boolean) under shapes of its variables, and `source_ro`: if a program that calls one loop reads well for a capability, then in every state that a run of it reaches that capability's cells, and all regions, are as they were.
2. `Brownfield/S2B/CaresName.lean`: `wv_ck`, the reading of the writer by the kernel; `wv_name_kept`, every state; `wvc_fault_name` and `wvc_ran_name`, the two older theorems with the name; `wvc_closed_name`, `\.` in two cells.

## Predictions
| id | prediction |
|---|---|
| NM1 | ReadOnly.lean is green within 3 builds, on propext, Classical.choice and Quot.sound at most. |
| NM2 | `wv_ck` is true and `wv_ck_buffer` false, each by the kernel. *Half known: `tools/cares_pointer_places.py` read the same places out of the text before this pin.* |
| NM3 | `wv_name_kept` asks for three things: sound regions, that `name` is one of them, and that the two pointers differ. Not for a room, a label or a NUL. |
| NM4 | `wvc_ran_name` has the premises of `wvc_ran`, none added, and its end implies that of `wvc_ran`. |
| NM5 | CaresName.lean is green within 2 builds. |
| NM6 | Reds, one error each: the reading of the writer with the two pointers' shapes exchanged, claimed true; `wv_name_kept` said of the buffer's cells; a step where the reading asks nothing of a store. |
| NM7 | No statement or proof that is there now is changed, and no heartbeat limit is raised. |

**What the theorem will still not say:** what the buffer holds at a FAULT. In the runs it was full with the first bytes, on 20,244 of 20,244.

## What would show it wrong
- A value that comes back into the loop's seventh place from anywhere but that place: the reading would refuse the writer, and `any` in a pointer's place would be the reason.
- A step of the first language that writes a cell and is not `store`.

## Addendum 1 (row 1091, the 332nd head, 2026-12-22, before the run of what it speaks of)
Found by the non-author read: at the addresses of `wvc_ran_name` the name lies in front of the buffer, 2^29 cells away, and an overflow goes the other way. So there the name's cells do not tell the checked writer from the unchecked one. They would where the name begins right behind the buffer, and that place `wvc_fault_name` leaves out (its premise `hap`). `s4/cares_name_behind.py` runs both. A test and no proof.

| id | prediction |
|---|---|
| NM8 | At the addresses of `s4/run_cares.c` the UNCHECKED writer leaves the name as it was too, on 29,820 of 29,820. *Known from the addresses, not run.* |
| NM9 (it can fail) | With the name right behind the buffer the checked writer ends as `wvc_ran_name` says for its own addresses, on 9,576 and 20,244 calls, and changes the name on none. |
| NM10 | With the name there, in the room that 1.11.0 computes, the unchecked writer puts a 0 on the name's first byte on 191 names, and is right on the other 5,280. *Half known: CB7 of `s4/`.* This is the control of NM9: the name's cells are looked at in the same way. |
