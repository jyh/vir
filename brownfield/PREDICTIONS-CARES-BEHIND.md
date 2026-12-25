# PREDICTIONS-CARES-BEHIND: the checked c-ares 1.11.0 writer with the name right behind the buffer, the price and the pins (row 1094)

Written 2026-12-22 by the 335th vir head, on local branch `brownfield-p1dom`, before the first build of any of it.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**What is missing.** `wvc_fault_full` says that the checked writer ends in FAULT where the bytes do not fit, with the name and the caller's other cells as they were and the buffer full with the first bytes. Its premise `hap` asks that the name does not lie in the first |out| cells from the buffer's start. That is the one place where the unchecked writer changes the name (191 of 5,471 names, `RESULTS-CARES-NAME.md`). For the checked one there is a test there and no theorem.

## What was found by looking first
- `hap` is a premise of the proof and not of the fact: the proof puts a buffer of |out| cells where the short one is, and such a buffer would lie on the name.
- **The name can be moved instead.** No primitive reads a pointer and none gives one (`pInterp` takes numbers and truth values, `MOp.apply` words and numbers), a cell holds a number, and `load` and `store` ask only for a region and an index. So a run with its pointers renamed goes step by step with the first one, for every program with no `alloc`, no `free` and no pointer in its text.
- Then: move the name above everything, use `wv_fault_full` there, and come back. The other way that the row names, an induction of its own as for sudo's loop, was not needed.
- The machine's theorem uses the source's run and nothing else of `hap`, so its text can stay.

## Pins
| id | prediction |
|---|---|
| BH1 | `Brownfield/Rename.lean`, which names no program: `eval_ren`, `step_ren`, `run_ren`, `fault_renamed`; green in at most three builds, on propext, Classical.choice and Quot.sound at most. |
| BH2 | `wv_fix`: the writer's text has no pointer in it, for every renaming, by the kernel, on propext at most. |
| BH3 | `wv_fault_any`: the premises of `wv_fault_full` but `hap`, and two more, `hd` and `hw`; the same end, word for word. |
| BH4 | `wvc_fault_any`: the premises of `wvc_fault_full` but `hap`, and no more; the same end, word for word. |
| BH5 | A probe: `wvc_fault_full`'s statement from `wvc_fault_any`; and a store that is written down, with a buffer of two cells and the name `\.` in the three cells right behind it, for which `hap` is false and `wv_fault_any` speaks. |
| BH6 | Reds, each at a line that is written into its file before the run. |
| BH7 | No Lean file that was there is edited, no heartbeat limit raised. |

**Price:** 5 to 7 Lean runs, the probe and the reds counted as one each; a stop at 9, and after the fourth build of one file.

## What would show it wrong
- An operation that gives a number out of a pointer, or compares two. `mop_ren` and `pInterp_ren` go over all of them.
- A renaming that sends two regions to one place: `Twin` alone would not see it, so `fault_renamed` asks that the renaming is injective and that no regions overlap, in both stores.

## What it will not say
Nothing in raw cells at the addresses of `s4/cares_name_behind.py`: `wvc_ran_full` is for the addresses of `s4/run_cares.c`. Nothing new of a run that returns: there the older theorems have no such premise.

## Addendum 1 (2026-12-22, row 1102, by the 336th head; before the first build of what it speaks of)
**The object:** the same call in raw cells, at the addresses of `s4/cares_name_behind.py`: the buffer at 0x200300001000 with Lu cells, the name in the cells right behind them, its address in the third word from the top of the environment's four.

**What was found by looking first.** The row asked whether `wfR`, `callR`, `heldR` and the others can take the name's place as a variable. They need not. Their one hard part, that the machine's memory represents the store, has a general form since row 1077 (`rep_of_held`: for every store that the machine holds, cell by cell). So a start of its own, with four regions side by side, is one new file, and none of the ten files that use `Called` is touched. The name's bytes at another place are the old lemmas' by `bsR_move` (row 1094).

| id | prediction |
|---|---|
| BH8 | `Brownfield/S2B/RanBehind.lean`: `wvc_ran_behind`, green in at most three builds, on propext, Classical.choice and Quot.sound at most. Its end is that of `wvc_ran_full`, with the name's cells and the M cells behind them counted from the buffer's start. |
| BH9 | Its premises are those of `wvc_ran_full`, with `CalledB` in the place of `Called`: that differs from `Called` in the two lines that say where the name is. |
| BH10 | `wvc_closed_behind`, no premise left: `\.` behind a buffer of two cells: FAULT, the buffer 1 and 46, the name 92, 46, 0, the cell behind it as it was. In the same file. |
| BH11 | Reds, each at a line that is written into its file before the run: the name's cells said one cell further on; the cells behind the name said to begin on its NUL; a machine whose word for the name's address is one cell short. |
| BH12 | No Lean file that was there is edited, no heartbeat limit raised. |

**Price:** 2 to 5 Lean runs, the reds counted as one; a stop at 7, and after the fourth build of the file.

**What would show it wrong:** a start that no machine has (BH10 is one that has it), or that is not the one of `s4/cares_name_behind.py`: its runner writes `USER + 8 * room` as the name's address and the name's bytes in the cells from `room` on.
**What it will not say:** anything of the unchecked writer, which on the closed call puts a 0 on the name's first byte (a test), or of a name with a gap in front of it; for that `wvc_fault_any` stands, in the layout's terms.

## Addendum 2 (2026-12-22, row 1103, by the 337th head, who read rows 1102 and 1100; before the run of what it speaks of)
| id | prediction |
|---|---|
| BH13 | bf-1487, `attempts/Read1103Probe.lean`, `saltbuild EXIT=0`: two closed calls of `wvc_ran_behind` where the bytes fit, with the name right behind the buffer: `\.` behind three cells (3; 1, 46, 0), and `a..`, which the specification refuses, behind two (4294967295; 1, 97); the name as before in both. |
