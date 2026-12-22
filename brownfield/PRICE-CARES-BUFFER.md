# PRICE-CARES-BUFFER: what the buffer holds when the checked c-ares writer ends in FAULT (row 1092)

Written 2026-12-22 by the 332nd vir head, on local branch `brownfield-p1dom`. A price and a design; no Lean of it is written. Read on the same day by the 333rd head, who wrote the reading below in Python as the design has it and ran it on the term (*row 1096*): it says yes, after one addition, the start.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**What is missing.** `wvc_ran_name` says of a call that ends in FAULT that the name and the cells around the buffer are as they were, and nothing of the buffer. In the runs it was full with the first bytes of what `enc` writes, on 20,244 of 20,244 (`logs/cares1085-ran-001.log`). With that proved, every cell of the two buffers and around them is known after every call.

## What was found by reading
- **"Each cell is written once" is not needed.** Row 1092 feared that it is. A run in the enlarged buffer goes step by step with the real one up to the refused access (`run_under`), so at the FAULT the real buffer holds what the enlarged one holds at that step. The enlarged run ends with `enc`'s bytes in it. So it is enough that behind that step **no store goes below the end of the real buffer.**
- **The stores go up, one cell at a time.** The loop's argument is a tag and ten values; the fourth of the eleven is the index in the buffer. Read once for each tag, 0 to 32, with the tests on the tag decided (*row 1096:* this said 33; the calls hand on 1 to 32, and 0 is the start's): all 6 stores are at that index, the 3 loads of the buffer too, each right in front of a store; the call behind a store hands on the index + 1; every other call hands it on as it is. The two calls that set it to 0 are at tag 0, which is the start and is handed on by no call. No call stands under a frame. (Two scripts read this out of the text of the term. A test and no proof.)
- **So the refused access is at an index not below the room,** and what follows it in the enlarged run is not either. (By the step of one it is the first cell behind the buffer. That can be said too, for nothing.)

## The design
1. `Brownfield/Rising.lean`, which names no program: ReadOnly.lean's reading once more, with numbers. A state has a number b, the index that the loop's argument holds. New shapes: `num n`, a known number, for the tag; `idx`, the number b; `idx1`, b + 1. The reading of a body is asked **for each tag that a call can hand on**, a finite list which is given: a test of a known number is decided, and the other branch is not read. It asks that a store or a load through the buffer's pointer is at `idx`, that a call stands under no frame, and that it hands on `idx` or `idx1` and a tag of the list. **The start is read by itself** (*row 1096;* this was missing): its tag is 0, which is in no call's list, and its two calls hand on the NUMBER 0 and not `idx`, so the reading with `idx` in the index's place refuses both. At the start the index's place has the shape `num 0`, as the start's own argument has it, b is 0, and a call may hand on `num 0` for `idx` there. Soundness along `stepIR`: b never falls, and a cell of the buffer below b is not changed any more.
2. A second form of `small_stuck` (SmallRoom.lean): it gives the state of the real run at which it is stuck, and the state of the enlarged run at the same step, one under the other. The present one throws the second away. The access that is refused goes through the buffer's pointer (the name has its whole room in both), so by the reading b is not below the room there.
3. `Brownfield/S2B/CaresFull.lean`: the reading of the writer by the kernel; then `wv_fault_small`, `wvc_fault` and `wvc_ran` once more, with the buffer: at a FAULT its Lu cells hold the first Lu bytes of `enc nm`. A closed call: `\.` in two cells holds 1 and 46.
4. Reds: a call that hands on the index as it is behind a store, claimed to rise by one; the claim with the bytes moved by one cell; the reading without the tag, which has to refuse the two calls that set the index to 0.

| step | builds |
|---|---|
| 1 | 2 to 3 |
| 2 and 3 | 1 to 2 |
| 4 | 1 |
| **all** | **4 to 6** |

Stop at 7, and after the third build of step 1. The new idea is the number b, which changes at a call while the shapes speak of it; ReadOnly.lean's `Inv` has nothing that changes. The kernel reads the body once for each of 33 tags; `wv_ck` reads it once and its file took under 2 seconds.

## What would make it wrong
- A primitive that the reading has to compute. The index is written `(b + 1) - 1` at the loads: `add` and `sub` of a known number have to be understood, and nothing else.
- A frame that holds a shape which speaks of b when b changes. No call stands under a frame, so none is there; the reading has to refuse one.

*Dated 2026-12-22, the 333rd head: done (`RESULTS-CARES-BUFFER.md`): five Lean runs, the audit and the reds among them. The design held with the start put in. The third red of step 4 fell away: the reading allows an index that stays as it is behind a store.*
