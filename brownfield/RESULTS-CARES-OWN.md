# RESULTS-CARES-OWN: in a buffer of the size that c-ares 1.11.0 itself counts, the name writer cut out of it (CVE-2016-5180), compiled WITHOUT bounds checks, writes exactly ONE cell behind the buffer, with a 0, for every name below 2^20 bytes whose last label ends on an escaped dot; the specification's bytes pass that count for no other name (row 1115)

Scored 2026-12-22 by the 342nd vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-OWN (5ad1b4c4). Two Lean runs, bf-1511 and bf-1512.
The writer is that of c-ares 1.11.0, public and repaired since 2016; nothing here goes beyond the function and its two buffers.

**In one sentence** (`wv_own_size`, `Brownfield/S2B/CaresOwn.lean`): on every machine that calls the writer as `s4/` calls it, with a name without a NUL whose last label ends on an escaped '.', whose cells, its NUL and what stands behind the NUL counted, are fewer than 2^20, and with a buffer of `cntL nm` cells, the count of c-ares 1.11.0 for the name, the program that the compiler makes without checks comes back with the status of a normal return and the answer `cntL nm + 1`; the buffer holds the bytes of the specification but the last, the one cell behind the buffer holds a 0, and the M cells behind that one, any M from 1 to 2^20, are as they were. The program that it makes of the same source with checks comes back with the status FAULT, and the cell behind the buffer is as it was.

**Which names** (`enc_gt_iff`, `Brownfield/GreenCaresOn.lean`, over the specification alone): for EVERY list of bytes s, `cntL s < (enc s).1.length ↔ endsEscL s`. The bytes of the specification are more than the library's count exactly for the names whose last label ends on an escaped '.'. For those (`enc_on`) the specification accepts the name, the bytes are ONE more than the count, and the last byte is a 0. The half off the bug is the older `enc_le` (`RESULTS-CARES-RELATION.md`).

Until now the overflow of this writer was said for a buffer of any size (`wv_overflow_pair`, `RESULTS-CARES-SHORT.md`), and the library's count was held against the bytes only for the names that fit it. This puts the two together.

## How
- **The count and the bytes, on the bug:** `rel_on`, by the recursion of `rel_main`, label by label. At the last label the scan ends on an escaped '.', so the name's last byte is '.' (`escEnd_last`) and the count adds no place for the root; the writer writes the root's 0 all the same. That is the one byte.
- **The machine:** `wvu_ran` and `wv_overflow_pair` at Lu = `cntL nm`. No new premise but `endsEscL nm`; no theorem of the compiler is touched.

## The closed call (`wv_own_closed`)
`\.` in TWO cells, its count (`cnt_dot`), on a machine whose status cell and buffer cells held a pattern:

| | the answer | the status | the buffer's two cells | the cell behind them | the next |
|---|---|---|---|---|---|
| before the call | | 0xA5A5A5A5A5A5A5A5 | the pattern | the pattern | the pattern |
| without checks | 3 | 0, a normal return | 1, 46 | **0** | the pattern |
| with checks | not said | 1, FAULT | not said | **the pattern** | not said |

## Against the image's bytes
`s4/cares_own.py` (`logs/cares1115-own-001.log`) runs each of the 5,471 names of `tools/cares_native.py` in a buffer of its own count. On the 191 names on the bug `s4/image/cares-plain` ends on 191 with a normal return, the answer one more than the room, and exactly one cell behind the buffer written, with a 0; `cares-chk` ends on 191 in FAULT with no cell at or behind the buffer's end changed. On the 5,280 names off the bug both programs end as `wvu_ran` says with no cell at or behind the buffer's end changed. The three controls (the bytes cut at the room; a '.' for the last 0; one byte more off the bug) pass on none. That is a test of the theorem's words, and no proof.

## Scores
| id | verdict | measured |
|---|---|---|
| OW1 | a record | asked before the pin: `tools/cares_own_check.py`, exit 0, on 191 and 3,436 names on the bug in two populations |
| OW2 | **HOLDS** | bf-1511 `saltbuild EXIT=0`, the first build; 4.0 seconds for the file |
| OW3 | **HOLDS** | the same build; 5.6 seconds for the file |
| OW4 | **HOLDS** | the same build |
| OW5 | **HOLDS** | one build; `rel_on` and `enc_on` on propext and Quot.sound, `enc_gt_iff`, `wv_own_size` and `wv_own_closed` on propext, Classical.choice and Quot.sound; no heartbeat limit is named in either file |
| OW6 | **HOLDS** | bf-1512 `saltbuild EXIT=1`, five errors, at 17, 26, 35, 51 and 65 as written there, each a type mismatch (the last three of an argument; the pin had said so of the third only) |
| OW7 | **HOLDS** | `logs/cares1115-own-001.log`, the first run |
| OW8 | **HOLDS** | the two Lean files and the file of the reds are new |

2 to 3 Lean runs were pinned. It took 2.

## What it is not
- **Not the library's call of its writer.** The writer is cut out of `ares_create_query`. There the name's bytes are the front of a longer allocation: the header's 12 stand before them and the 4 of the query's type and class behind them, so the writer's byte too many falls inside the allocation, and the byte behind the allocation is the last one of the class (`RESULTS-CARES-HARM.md`, a test). Here the buffer is the name's alone, and the byte behind it is the name's last, the root's 0.
- **Not the library's check of 255 bytes on the count,** which in 1.11.0 stands before the allocation and the writer: a name whose count is over 255 never reaches the writer there, and the theorem speaks of such names too.
- **The machine does not compute the count.** `cntL` is the specification's count, and the call is given it as the size of the buffer. That it is the value of the library's counting loop is the subject of older pages (`cntK_eq` in `Brownfield/GreenCaresRel.lean`; `RESULTS-CARES-COUNT-X86.md` for the loop's code); the loop and the writer are not run one after the other here.
- **"Exactly one cell" is said of the cells behind the buffer up to M, any M to 2^20.** As in `wvu_ran`: of the program's own stack, environment and work cells, and of the rest of the memory, nothing is said; nothing of a name that lies behind the buffer, where the 0 would fall on it (one closed call of that is `wvu_closed_behind`); nothing of what the caller loses with the cell. A cell that held a 0 before holds a 0 after: "written" is the specification's word, and the closed call and the test show it on a pattern.
- **"For no other name" is a sentence about the specification,** `enc_gt_iff`: for a name off the bug the bytes are no more than the count. That the unchecked program then writes no cell behind the buffer follows from `wvu_ran` (all of its bytes stand from the buffer's start, and the cells behind them are as they were), and is not stated as a theorem of its own; the test has it on 5,280 names.
- "Comes back", the machine, a cell and the program are what they are in `RESULTS-CARES-SHORT.md`.

*Not yet read by a head who did not write it.*
