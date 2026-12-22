# RESULTS-CARES-BUFFER: where the checked c-ares 1.11.0 writer ends in FAULT, the buffer is full with the first bytes of the right answer (row 1095)

Scored 2026-12-22 by the 333rd vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-BUFFER (87faade0; its addendum fd2287a1). Five Lean runs: bf-1465, red; bf-1466, red, with `Rising.lean` green; bf-1467, both files green; bf-1468, an audit, green; bf-1469, the reds.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**In one sentence** (`wvc_ran_full`): put any name, with its NUL and any bytes behind it, and a buffer of one cell or more at the addresses where `s4/` ran the code, 2^20 cells each at most, and call the checked writer: where the bytes that `enc` writes for the name do not fit the buffer it ends in FAULT, and each of the buffer's cells holds the byte that `enc` has in its place.

The premises are those of `wvc_ran_name`, word for word, and the old end follows from the new one (`old_from_new`, `attempts/CaresFullProbe.lean`). With what that theorem has already, every cell of the name and what lies behind it, of the buffer, the 512 cells in front of the buffer and any number behind it, up to 2^20, is known after every such call, whether it returns or faults.

A closed call, with no premise left (`wvc_closed_full`): `\.` in the two cells that 1.11.0 allots for it. The right answer has three bytes, 1, 46, 0. The status is FAULT, the two cells hold 1 and 46, and the cell behind them the pattern that it held.

## How: the index goes up, read out of the code by the kernel
The writer in a buffer that is too short goes step by step with the same writer in one that is long enough, until an access is refused (`SmallRoom.lean`). At that moment both buffers hold the same in the cells that the short one has. The long run goes on and ends with the right bytes. So it is enough that behind that moment no store goes below the short buffer's end.

`Brownfield/Rising.lean` reads that out of a code, and names no program. A state has a number b, the index at which the loop is; the shapes of values speak of it: a known number, b + k, the buffer's pointer, another pointer. The reading asks that every store goes through the buffer's pointer at b, and every load too or through another pointer; that a call hands on b or b + 1; and that no call stands under a frame. A test of a known number is decided and the other branch is not read, so the loop's body is read once for each tag that a call hands on, 1 to 32, and once for the start, where b is 0. The kernel does that on the writer's term (`wv_rises`; the file takes 9 seconds). The list of tags is given, and there is no shorter one. With any one of the 32 taken out the reading says no (`wv_tags_needed`, `attempts/CaresFullTags.lean`, bf-1470, *row 1097*); that alone would leave room for two tags that only each other hand on. There are none: from the start's calls, 1 and 3, all 32 are reached (*row 1099*, a script's reading of the term, not the kernel's).

Then b never falls, and no cell below b changes any more (`step_up`); and an access that the short buffer refuses, and the long one does not, is at a b not below the short one's end (`refused_at`).

That the index may stay as it is behind a store is allowed, and does no harm: it is only not allowed to fall.

## The theorems
| name | file | what it says |
|---|---|---|
| `small_fills` | `Brownfield/Rising.lean` | names no program: a term whose code reads well for a buffer, and which returns where that buffer is longer and changes a cell that the short one has not, faults in the short one, and that holds, cell by cell, what the full run leaves there |
| `refused_at` | the same | the refused access is not below the short buffer's end |
| `wv_rises` | `Brownfield/S2B/CaresFull.lean` | the reading of the writer: yes |
| `wv_fault_full` | the same | `wv_fault_small` with the buffer: the source language, no bound on the name or the buffer but that each label is shorter than 2^31 bytes (*row 1097:* this said "no bound on sizes"; `wvc_ran_full` needs none, for its name has at most 2^20 cells) |
| `wvc_fault_full` | the same | `wvc_fault_name` with the buffer, in the layout's terms |
| `wvc_ran_full` | the same | the first sentence, in raw cells |
| `wvc_closed_full` | the same | `\.` in two cells: FAULT, 1, 46, and the pattern behind them |

## Scores
| id | verdict | measured |
|---|---|---|
| BU1 | **HOLDS** | Rising.lean green at its second build. The first (bf-1465) had one mistake, a shape that Lean could not find by itself |
| BU2 | **HOLDS** | by the kernel, on propext alone |
| BU3 | **HOLDS** | green at its first build (bf-1466), on the premises of `wv_fault_small` |
| BU4 | **HOLDS** | bf-1467; and bf-1468 green: `old_from_new` has `wvc_ran_name`'s text for its statement |
| BU5 | **HOLDS** | the cells held 0xA5A5A5A5A5A5A5A5 before |
| BU6 | **HOLDS, one red is another than was pinned** | bf-1469 `saltbuild EXIT=1`, three errors, at 31, 108 and 132 as the addendum has them: each cell said to hold the next byte; the start read like every other tag; a reading that lets the index fall. The third replaced one that would have been a mutant of nothing, and the addendum said so before the run |
| BU7 | **HOLDS** | two new files and two in `attempts/`; no heartbeat limit raised (`wv_rises` and `wv_af_open` have `maxRecDepth 200000`) |
| BU8 | *known* | `s4/cares_ran.py`, which asks for the buffer's cells now: 9,576 of 9,576 and 20,244 of 20,244 (`logs/cares1095-ran-001.log`). *Row 1097:* said to be full but for its last cell, 0 of 20,244 (`logs/cares1097-ran-001.log`) |

## What it is not
- **The name may not lie in the first |out| cells from the buffer's start** (`hap` in `wv_fault_full` and `wvc_fault_full`; at the addresses of `wvc_ran_full` it does not). With the name right behind the buffer the runs end in the same way, 20,244 of 20,244 (`s4/cares_name_behind.py`): a test. *Row 1094:* the premise is not needed: `wvc_fault_any` has the same end without it (`RESULTS-CARES-BEHIND.md`), and in raw cells `wvc_ran_behind` has both ends for the name right behind the buffer (*row 1102*).
- **Where the fault is, is not said in so many words.** `refused_at` has it that the access is not below the buffer's end; that it is the first cell behind it is not stated.
- `small_fills` is for a program that is one call of one loop, with no `alloc` and no `free`, which binds nothing but bare values, takes no sum apart (`case`), stores through that one buffer and nowhere else, and makes its index with `add` and `sub` of known numbers. (*Row 1097:* the `case` and the one buffer were not said here.) A reading that says no says nothing about the program.
- A buffer of no cell is outside of `wvc_ran_full`, and the addresses are those of `s4/run_cares.c`.
- FAULT is a status with which the machine comes back to its caller. That the buffer holds the first bytes of a right answer does not make them one: a caller that does not look at the status has a text without its end.
- The machine is x86lean's model, and a cell of 64 bits holds one byte. It is one function of c-ares, cut out as `object-CARES/` says.

## The price
`PRICE-CARES-BUFFER.md` had 4 to 6 builds, the run of the reds counted as one. It took 5, the audit counted too.

*Read by another head the same day (row 1097, 99660179..5f58af06): the theorems say what this page says of them, no score changes; the sentences marked row 1097 are from that read.*
