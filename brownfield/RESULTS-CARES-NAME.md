# RESULTS-CARES-NAME: the checked c-ares 1.11.0 writer never changes the name, whether it returns or ends in FAULT (row 1085)

Scored 2026-12-22 by the 331st vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-NAME (0c679219). Four Lean runs: bf-1454, red; bf-1455, both files green; bf-1456, an audit, green; bf-1457, the reds. Not yet read by another head.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**In one sentence** (`wvc_ran_name`): put any name, with its NUL and any bytes behind it, and a buffer of one cell or more at the addresses where `s4/` ran the code, 2^20 cells each at most, and call the checked writer: it returns the bytes that `enc` writes for the name where they fit the buffer, and ends in FAULT where they do not; and in both cases the name with all that lies behind it in its cells, the 512 cells in front of the buffer and any number behind it, up to 2^20, hold what they held.

`wvc_ran` had this for the cells around the buffer, and for the name only where the bytes fit. The premises are the same, and the new end implies the old one (`old_from_new`, `attempts/CaresNameProbe.lean`).

**And of every state on the way** (`wv_name_kept`), for the writer in the source language, with no bound on sizes or addresses: from any store with sound regions in which `name` is a region and `q0` another pointer, each state that a run reaches has the name's cells as they were. The run may return, fault or go on, and the name need not have a NUL. A run of the code cannot show this: a cell that is written and put back does not show at the end.

## How: a reading of the code, checked by the kernel
A value gets one of four shapes with respect to the name's pointer: anything; not that pointer; the loop's own function; a pair of two shapes. `ck` reads a code under the shapes of its variables and asks two things: that each store goes through a value which is not that pointer, and that each call calls the loop itself with an argument of the loop's shape. The loop's shape is given: of its eleven values the seventh, the buffer's pointer, is not the name's. The kernel runs the reading on the writer's term (`wv_ck`). `Brownfield/ReadOnly.lean` proves that it is right for every program that is one call of one loop: a step keeps the shapes, the regions and the pointer's cells (`step_ro`), so a run does, and so does the source's run (`source_ro`).

The code is read open, with shapes for its two free variables and no addresses. No second run, no enlarged buffer and no block of the writer is looked at. Of the buffer the same reading says no (`wv_ck_buffer`), as it must.

## The theorems
| name | file | what it says |
|---|---|---|
| `source_ro` | `Brownfield/ReadOnly.lean` | names no program: a term whose code reads well for a pointer leaves that pointer's cells as they were in every state |
| `wv_ck`, `wv_ck_buffer` | `Brownfield/S2B/CaresName.lean` | the reading of the writer: yes for the name, no for the buffer |
| `wv_name_kept` | the same | every state of the source's run |
| `wvc_fault_name` | the same | `wvc_fault` with the name, in the layout's terms |
| `wvc_ran_name` | the same | the first sentence, in raw cells |
| `wvc_closed_name` | the same | `\.` in two cells: FAULT, and 92, 46, 0 in the name's cells; no premise left |

## Scores
| id | verdict | measured |
|---|---|---|
| NM1 | **HOLDS** | ReadOnly.lean green at its second build. The first (bf-1454) had one mistake, the type of a constructor in the statement of `store_clean` |
| NM2 | **HOLDS** | both by the kernel, on propext alone |
| NM3 | **HOLDS** | the three premises are `hw`, `hnR` and `hne` |
| NM4 | **HOLDS** | bf-1456 green: `old_from_new` has `wvc_ran`'s text for its statement |
| NM5 | **HOLDS** | CaresName.lean green at its first build; every printed name on propext, Classical.choice and Quot.sound at most |
| NM6 | **HOLDS** | bf-1457 `saltbuild EXIT=1`, three errors, at 21, 51 and 228 as pinned: the exchanged shapes are refused by the kernel; the cells of the buffer are not the name's; without the question about a store `store_clean` has nothing to stand on |
| NM7 | **HOLDS** | two new files and two in `attempts/`; no limit raised |

The pins of the reds were in the file before their run, and the commit that holds them is four seconds younger than the start of that run: the hook had refused it once, for a path in the log of bf-1454.

The runs of `s4/`, judged again with the name in the second case (`s4/cares_ran.py`, `logs/cares1085-ran-001.log`): 9,576 of 9,576 and 20,244 of 20,244.

## What it is not
- **What the buffer holds at a FAULT is not said.** In the runs it was full with the first bytes, on 20,244 of 20,244.
- `source_ro` is for a program that is one call of one loop, with no `alloc` and no `free`. A reading that says no says nothing about the program.
- A buffer of no cell is outside of `wvc_ran_name`, and the addresses are those of `s4/run_cares.c`, as in `wvc_ran`. `wvc_fault_name` keeps the premise of `wvc_fault` on where the name lies.
- `wv_name_kept` is about the source language's states. For the machine only the end of the call is stated.
- The machine is x86lean's model, and a cell of 64 bits holds one byte. It is one function of c-ares, cut out as `object-CARES/` says.

## The price
`PRICE-CARES-NAME.md` had 4 to 5 builds. It took 2, one audit and one run of the reds.
