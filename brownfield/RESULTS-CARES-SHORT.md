# RESULTS-CARES-SHORT: a buffer that is too short, for every name below 2^20 bytes: the name writer cut out of c-ares 1.11.0 (CVE-2016-5180), compiled WITHOUT bounds checks, returns as if all were well and writes the rest of its bytes into the caller's cells behind the buffer (row 1112; part 3 of PRICE-OVERFLOW.md)

Scored 2026-12-22 by the 340th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-SHORT (b41b3a44). Two Lean runs, bf-1507 and bf-1508.
The writer is that of c-ares 1.11.0, public and repaired since 2016; nothing here goes beyond the function and its two buffers.

**In one sentence** (`wv_overflow_pair`, `Brownfield/S2B/CaresShort.lean`): on every machine that calls the writer as `s4/` calls it, with a name whose cells, its NUL and what stands behind the NUL counted, are fewer than 2^20, and whose encoded bytes are more than the Lu cells, one at least, that the call gives to the buffer, the program that the compiler makes without checks comes back with the status of a normal return, and the bytes from the number Lu on stand in the cells behind the buffer; the program that it makes of the same source with checks comes back with the status FAULT, and those cells are as they were.

**And without the case split** (`wvu_ran`): for every such name and every size of buffer from 1 to 2^20 cells the unchecked program returns normally, the answer is the number of the bytes, or 4294967295 where the name is refused, ALL of the bytes that the specification `enc` gives stand from the buffer's start on, and these cells are as they were: the name, the 512 in front of the buffer, and any M up to 2^20 behind the later of the two ends. Of the rest of the memory it says nothing (*row 1114*; see below). The size that the call gives does not come up in what it says of the cells: the program does not look at it.

This is the first theorem of this layer in which the harm that missing checks do is said for every input and not for a call.

## How
- **The code does not look at a length** (`blind_x86`, `RESULTS-OVERFLOW.md`): a call with a buffer that is too short runs as the call with one that is long enough.
- **The step from there to the source** (`compile_x86_short`, `Brownfield/S2B/ShortCall.lean`, which names no program): the source runs in a store whose buffer has room; the machine's call says less. The compiler's older theorems give what `blind_x86` asks of the longer run: `StepOk` at each state, no fault, no overflow (`wn_end`: a run that ends in `done` met none, for a step has one outcome).
- **The older theorem says what the longer call writes:** `wvu_ran` is `wvc_ran`'s first end (`RESULTS-CARES-RAN.md`) with a store whose buffer has max(Lu, the number of the bytes) cells. Those from Lu on are the caller's own cells behind the buffer, whatever they held.
- **How many bytes:** at most two more than the name's (`enc_le2`), so they stay below 2^20.

## The closed call (`wvu_closed_short`; with checks too, `wv_closed_pair`, *row 1114*)
`\.` in ONE cell, on a machine whose status cell and buffer cells held a pattern:

| | the answer | the status | the buffer's one cell | the two cells behind it | the third |
|---|---|---|---|---|---|
| before the call | | 0xA5A5A5A5A5A5A5A5 | the pattern | the pattern, twice | the pattern |
| without checks | 3 | 0, a normal return | 1 | **46, 0** | the pattern |
| with checks (`wv_closed_pair`) | not said | 1, FAULT | not said | **the pattern, twice** | not said |

It is also the first call that has been put through `blind_x86` with two lengths that differ, 1 and 3: its premises hold together.

## Against the image's bytes
`s4/cares_short.py` (`logs/cares1112-short-001.log`) holds the runs of `s4/image/cares-plain` against what `wvu_ran` says: 29,820 of 29,820 calls end so. On 20,244 of them the bytes do not fit, 72,448 bytes stand behind a buffer, 66 at most on one call. `cares-chk` ends in FAULT on these 20,244, with nothing changed at or behind the buffer's end. The two controls, the bytes cut at the room and one byte more, pass on none. That is a test of the theorem's words, and no proof.

## Scores
| id | verdict | measured |
|---|---|---|
| SY1 | **HOLDS** | bf-1507 `saltbuild EXIT=0`, the first build; 4.5 seconds for the file |
| SY2 | **HOLDS** | the same build |
| SY3 | **HOLDS** | the same build |
| SY4 | **HOLDS** | the same build |
| SY5 | **HOLDS** | one build; on propext, Classical.choice and Quot.sound; no heartbeat limit is named in either file |
| SY6 | **HOLDS** | bf-1508 `saltbuild EXIT=1`, three errors, at 15, 33 and 46 as written there: unsolved goals, the kernel's refusal, a type mismatch |
| SY7 | **HOLDS** | `logs/cares1112-short-001.log`, the first run |
| SY8 | **HOLDS** | the Lean files are new |
| SY9 | **HOLDS** | *row 1114, addendum 1:* bf-1509 `saltbuild EXIT=0`, the first build; the six theorems of `CaresShort.lean` on propext, Classical.choice and Quot.sound at most |
| SY10 | **HOLDS** | bf-1510 `saltbuild EXIT=1`, four errors, at 15, 33, 46 and 59; the new one a type mismatch: the stack pointer is 0x200110100000 where the mutant says 0x2001100FFFF8 |
| SY11 | **HOLDS** | measured in the pin, before the build: lines 130 to 139 are byte for byte those of ea59a1e4 |

3 to 5 Lean runs were pinned. It took 2: the pieces had been found and named by the head before. Row 1114's addendum pinned two more, and took two.

## What it is not
- **Not a name that lies right behind the buffer,** where the bytes would fall on it while it is read. Here the name stands in front, 2^29 cells away. One closed call of that place is a theorem, `wvu_closed_behind` (`RESULTS-CARES-HARM.md`).
- **Not the whole of `ares_create_query`.** In the library the name's bytes are the front of a longer allocation, and the byte that it writes behind that is another one (`RESULTS-CARES-HARM.md`, a test). The cut also leaves out the library's check of 255 bytes on the count, which in 1.11.0 stands before the allocation and the writer (`object-CARES/ERRATA-CARES.md`): a name whose count is over 255 never reaches the writer there, and the theorem speaks of such names too (*a second non-author read, 2026-12-22*).
- **Not the size that 1.11.0 computes.** The theorem takes any size Lu. That 1.11.0's own count is too small for a name that ends in an escaped dot and that the writer accepts, and by one, is the subject of older pages (`RESULTS-CARES-RELATION.md` has the names that do fit it) and of tests; the two are not put together here. (*Row 1115:* they are since, in `wv_own_size`, `RESULTS-CARES-OWN.md`: in a buffer of that count it is one cell, with a 0.)
- **Nothing of an overflow that reaches the program's own stack, its environment or its work cells.** They are apart from the buffer at these addresses, and the layout says so. A return address behind the buffer is another question.
- **Nothing of a cell that the theorem does not name** (*row 1114*). `wvu_ran` names the status, the answer, the buffer's cells with M behind the later end, the 512 in front, and the name. The program's own stack, environment and work cells are written by it; of the cells between the name and those 512, and of the rest of the memory, nothing is said. The proof gives nothing there: those cells are not live, and the machine's theorem speaks of live cells.
- **Nothing of the caller:** what stands in those cells, and what comes of its loss, is not said. The theorem says "whatever they held".
- "Comes back" is: there is a number of steps after which the machine is at its caller's address with these cells, not stopped, and with the stack pointer above the return address. (*Row 1114:* `wv_overflow_pair` had said the address only, and that holds at the START too on a machine whose caller's address is the program's own entry; it says all three now, as `wvu_ran` did.) The machine is x86lean's model, a cell is a 64-bit word that holds one byte, and the program is the compiler's output for the term that this layer's translator makes of clang's -O0 IR. That `s4/image/cares-plain` holds the same program is known by that folder's runs and by no theorem.

*Read by the 341st vir head, who did not write it (row 1114): no false theorem. Three LOW, all taken above: `wv_overflow_pair` said less of the return than `wvu_ran`; it had no closed call of its own; and the one sentence and its neighbour lacked premises (one cell at least; the name's cells with what is behind its NUL) and read as if every other cell were as it was. Two NOTE: the third red shows that its proof does not give the false statement, not that the statement is false; "the first theorem of this layer" rests on RESULTS-OVERFLOW's sentence of the same day and on the older theorems' premises of room, with no census by script.*
