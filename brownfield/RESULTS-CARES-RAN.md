# RESULTS-CARES-RAN: the name writer of c-ares 1.11.0 with bounds checks, from raw cells to raw cells (row 1087)

Scored 2026-12-22 by the 330th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-RAN (ab47181d). Two Lean runs: bf-1449, the file green at its first build, and bf-1450, the reds. Read on the same day by the 331st head, who wrote none of it (row 1089): `wvc_ran` says what the sentence below says, and no score changes. The two closed calls were too weak and are restated, in three more runs, bf-1451 to bf-1453. What that read put in is marked *row 1089*.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**In one sentence** (`wvc_ran`): put any name, with its NUL and any bytes behind it, and a buffer of one cell or more at the addresses where `s4/` ran the code, 2^20 cells each at most, and call the checked writer: if the bytes that the specification `enc` writes for the name fit the buffer, the machine comes back with their number, or with -1 where the name is refused, those bytes stand in the buffer, and the buffer's other cells and the name are as they were; if they do not fit, it comes back with the status FAULT; and in both cases the 512 cells in front of the buffer and any number behind it, up to 2^20, hold what they held.

So in this model the overflow of the CVE does not happen on any such call. **On the shortest name that ends in an escaped dot, `\.`, in the two cells that 1.11.0 allots, the call ends in FAULT and the cell behind the buffer holds the 0xA5A5A5A5A5A5A5A5 that it held** (`wvc_closed_fault`); in three cells it returns 3 with 1, 46 and 0 in the buffer, and the cell behind is as it was too (`wvc_closed_done`). Neither has a premise left. (The advisory's own example is `hello\.`; `wvc_ran` covers it as it covers every name.) They are also the first closed calls under `wvc_done` and `wvc_fault`: the premises of each are now known to be met by a machine.

*Row 1089:* on the machine that these two had at first every other cell read as 0. The byte that the unchecked writer leaves behind the two cells is a 0 as well (`s4/RESULTS-S4-CARES.md`, CB7), so "as it was" held there of the writer with the overflow too; the status alone told the two apart. The machine now has the pattern of `s4/run_cares.c` in the four cells from the buffer's start. `wvc_ran` was not touched by this: it speaks of whatever stands there.

## The theorems (`Brownfield/S2B/RanEvc.lean`)
| name | what it says |
|---|---|
| `wvc_ran` | the sentence above; it names no store, no layout and no term but the program |
| `labs_short` | a name of fewer than B bytes has no label of B bytes, so the premise on labels is gone |
| `retC_word` | the 32-bit answer in a 64-bit word: the length, or 4294967295 |
| `wvc_closed_fault`, `wvc_closed_done` | `\.` in two cells and in three |
| `wvc_prog` | the program that `s4/EmitCares.lean` prints as `chk` is this one. EmitCares.lean is a script file and cannot be imported. *Row 1089:* `emit_is_ran` in `attempts/Read1089Probe.lean` has its text, sha256 b198d1edead73dda, without its two `#eval` lines, and the kernel finds the same term, the same table of lengths and the same address |

## Scores
| id | verdict | measured |
|---|---|---|
| CR1 | **HOLDS** | green at the first build (37 s); the six printed names on propext, Classical.choice and Quot.sound at most |
| CR2 | **HOLDS** | neither the labels nor the name's place is asked. What is left: the name's bytes are not 0 and below 256, those behind it below 256, the sizes, each instruction 1 to 15 bytes long, a canonical return address, `Called` |
| CR3 | **HOLDS** | in the second case the theorem has the status alone, beside the cells around |
| CR4 | **HOLDS** | both imports stand |
| CR5 | **HOLDS** | `s4/cares_ran.py`, `logs/cares1087-ran-001.log`: 9,576 of 9,576 and 20,244 of 20,244. With the split moved by one cell none of the 4,105 calls with an exact fit passes, and none of the 4,103 that miss one cell |
| CR6 | **HOLDS** | bf-1450 `saltbuild EXIT=1`, three errors, at 25, 51 and 142 as pinned, each a refutation or a mismatch at the changed place |
| CR7 | **HOLDS** | one new Lean file, one comment completed, no heartbeat limit raised (three statements that the kernel evaluates have `maxRecDepth 200000`: *row 1091*) |
| CR8 (*row 1089*) | **HOLDS** | bf-1451 green (45 s): the two closed calls with the pattern behind the buffer |
| CR9 (*row 1089*) | **HOLDS** | bf-1452 green: `emit_is_ran` on propext; `old_zero`: the cell behind held 0 before |
| CR10 (*row 1089*) | **HOLDS** | bf-1453 `saltbuild EXIT=1`, two errors, at 24 and 60 as pinned: 0 behind the two cells is refuted, and a table with another length for `jcc` is not the theorem's |

## What it is not
- **At a FAULT `wvc_ran` says nothing of the name, nor of what the buffer holds.** In the runs the name was untouched and the buffer full with the first bytes, on 20,244 of 20,244. That the name is as it was is proved since: `wvc_ran_name`, from the same premises (`RESULTS-CARES-NAME.md`, row 1085). So is what the buffer holds: `wvc_ran_full` (`RESULTS-CARES-BUFFER.md`, row 1095).
- A buffer of no cell is outside of it. In `s4/` those are 5,471 of the 35,291 cases.
- The addresses are fixed: those of `s4/run_cares.c`. For any others there are `wvc_done` and `wvc_fault`, with their premises.
- The machine is x86lean's model, and a cell of 64 bits holds one byte. The runs were under Rosetta 2, not on an x86-64 processor. It is one function of c-ares, cut out as `object-CARES/` says.
- The theorem is about the list of instructions. That the bytes which were run are that list is the work of an assembler, a decoder and a comparison (`s4/RESULTS-S4-CARES.md`), and not of Lean.
- FAULT ends the call with a status. The repair of 1.12.0 is the size, and that is another theorem of this folder.

## The price
`PRICE-CHECKED-NEXT.md` had 2 to 3 builds for this step. It took 1 and the run of the reds. With it the five steps of that page are done: 3 builds and 3 runs of reds, where it had 7 to 11. (*Row 1089* took one build, one audit and one run of reds more.)
