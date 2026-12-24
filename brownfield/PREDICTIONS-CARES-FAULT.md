# PREDICTIONS-CARES-FAULT: a program with a value in the tight room faults in every smaller one, and the c-ares 1.11.0 writer is safe if and only if its bytes fit (row 1082)

Written 2026-12-22 by the 328th vir head, on local branch `brownfield-p1dom`, before any Lean of the objects below was written or built. The claim, the argument on paper and the price are the 327th head's (`PRICE-CHECKED-NEXT.md`, steps 1 and 2: 3 to 5 builds). The row stops at 4 builds for object 1, and after its second red.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

## The objects
1. `Brownfield/SmallRoom.lean`, which names no program. Take a typed term of the compiler's language without `alloc` and `free`, and two stores that are the same but for one region, which is longer in the second. If the run in the LARGE store returns and has changed a cell that the small one does not have, then the run in the SMALL store faults. The same with any store beside the small one.
2. `Brownfield/S2B/CaresFault.lean`, for the writer's compiled term `eTyW`, over any store around the two buffers. Let `out` be the bytes that `enc` writes for the name.
   - `wv_fault_small`: `out` longer than the buffer: a run that faults exists.
   - `wv_safe_iff`: no run faults if and only if `out` is no longer than the buffer.
   - a closed instance: the name `\.` and a buffer one cell too short, no premise left.
3. The reds.

Steps 3 to 5 of the price (the two ends at the machine) are another pin, after both files are green.

## Predictions
| id | prediction |
|---|---|
| CF1 (it can fail, and it decides) | Object 1 is green within 2 builds, object 2 within 2 more. Each printed name on propext, Classical.choice and Quot.sound at most. |
| CF2 | No block of the writer is looked at: of the writer, object 2 uses only its value in the tight room (`wv_value_typed_tight`), that it returns there (`wv_typed_halts_tight`), its typing, and that its numbers stay in range (`wv_srcInRange_typed`). |
| CF3 | What `wv_safe_iff` asks beyond the premises of `wv_value_typed_tight`: the addresses. The buffer starts at 0 or later, its first \|out\| cells end at 2^60 at the latest, and the name does not lie among them, for the large buffer has to have a place. Nothing is asked of what the buffer holds. |
| CF4 | The names on which the writer returns -1 before it writes need no case of their own: `out` is empty there and fits. |
| CF5 | The place of the fault is NOT said: that it is a write to the first cell behind the buffer stays a test (`tools/cares_fault_room.py`, 35,291 cases). The lemma knows only that some access was refused. |
| CF6 | Reds, one error each: object 1's lemma without the premise that a cell behind has changed; `wv_safe_iff` with a buffer one cell shorter than `out`; the closed instance in the tight buffer. |
| CF7 | No Lean file that is there now is edited and no heartbeat limit is raised. |

*Known before the pin, so no prediction:* the domain, asked of a model in every room from 0 to |out| + 1 on 5,471 names, 0 cases against.

## What would show it wrong
- A step of the first language that looks at a region's LENGTH other than through `load`, `store`, `alloc` and `free`: then the two runs part before the small one is refused.
- A last byte of `out` that the large run does not write: then no cell behind the small buffer changes. The buffer's old value in that cell is ours to choose, so it is chosen to differ.
- A premise on the addresses that a real call does not meet: the name less than |out| cells behind the start of the buffer. The theorem says nothing of such a call, and the page has to say so.
