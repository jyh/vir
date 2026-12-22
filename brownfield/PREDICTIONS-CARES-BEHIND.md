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
