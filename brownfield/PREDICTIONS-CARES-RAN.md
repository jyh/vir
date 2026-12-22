# PREDICTIONS-CARES-RAN: the name writer of c-ares 1.11.0 with bounds checks, from raw cells to raw cells (row 1087)

Written 2026-12-22 by the 330th vir head, on local branch `brownfield-p1dom`, before any build of the file below. It is step 5 of `PRICE-CHECKED-NEXT.md`: 2 to 3 builds, the reds among them; the row stops at 5.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**Why.** `wvc_done` and `wvc_fault` speak of a store, a layout and a `DriverCall`, and no closed call of either is proved, so it is not shown that a machine meets all their premises at once (found by row 1088's read). `s4/` ran this program at fixed addresses; a reader should be able to hold the theorem against those runs without learning what a layout is. `RanUc.lean` did this for sudo's loop.

## The object
`Brownfield/S2B/RanEvc.lean`. The machine is as `s4/run_cares.c` has it at the call (`Called`, RanUp.lean's: the two runners have the same addresses). The name is any list of bytes without a NUL, with its NUL and any bytes behind it; the buffer has one cell at least; the name with what is behind it, the buffer, and the M cells behind the buffer have at most 2^20 cells each.
1. `wvc_ran`: the machine comes back to its caller, and
   - the bytes that `enc` writes fit the buffer: status 0, the answer is their number, or 4294967295 where the name is refused; they are in the buffer from its start, its other cells and the name are as they were; or
   - they do not fit, and the status is FAULT;
   - and in both cases the 512 cells in front of the buffer and the M behind it are as they were.
2. `wvc_closed_fault`, `wvc_closed_done`: `\.` in the two cells that 1.11.0 allots, and in three. No premise left.
3. `wvc_prog`: the program that `s4/EmitCares.lean` prints as `chk` is this one.

## Predictions
| id | prediction |
|---|---|
| CR1 | The file is green within 2 builds. Each printed name on propext, Classical.choice and Quot.sound at most. |
| CR2 | Two premises of `wvc_fault` go: that labels are shorter than 2^31 bytes follows from the 2^20 cells, and where the name lies from the addresses. What is left is asked of the bytes, the sizes, the lengths of the instructions, the return address and the machine at the call. |
| CR3 | **At a FAULT nothing is said of the name or of what the buffer holds,** as in `wvc_fault` (row 1085). |
| CR4 | X86EvChk.lean and RanUc.lean can stand in one file. *Checked before the pin and so half known: the names that both sides' compiled files declare were read out of the files; no name is declared once on each side.* |
| CR5 (it can fail) | On the cases of `s4/` that the theorem covers, those with one cell at least, 29,820 of 35,291, the machine ended as the theorem says: 9,576 normal returns and 20,244 times FAULT. (The counts are subtractions made here: 5,471 cases have no cell, of which 1,366 fit, because nothing is written, and 4,105 do not.) To be counted by a script that states the theorem's two cases on its own and not through `cares_test.py`'s. |
| CR6 | Reds, one error each: status 0 for `\.` in two cells; the refused name's answer as 64 ones; the first case with fewer bytes than cells in the place of at most as many. |
| CR7 | No statement or proof that is there now is changed, and no heartbeat limit is raised. One comment of X86EvChk.lean was completed in the pin's commit (the premise `hap`, row 1088), so that file is built again. |

## What would show it wrong
- A name behind whose NUL the writer reads: then the bytes behind it would matter, and `wvc_ran` says that they do not.
- A layout premise that these addresses do not meet for a name or a buffer of 2^20 cells.

## Addendum 1 (row 1089, the 331st head, 2026-12-22, before any build of what it speaks of)
Found by the non-author read: the machine of the two closed calls has an empty memory around the name, and an empty memory reads as 0. The third byte that `enc` writes for `\.` is 0. So in two cells "the cell behind the buffer is as it was" would hold of the unchecked writer too, and in three cells the last 0 does not show that it was written. `wvc_ran` is not touched by this: it speaks of whatever the machine has in those cells. The machine now has `s4/run_cares.c`'s pattern in the four cells from the buffer's start, and both calls say what the cell behind holds.

| id | prediction |
|---|---|
| CR8 | RanEvc.lean is green at its first build with the two closed calls restated: 0xA5A5A5A5A5A5A5A5 behind two cells, and behind three. No other statement or proof changes. |
| CR9 (it can fail) | `attempts/Read1089Probe.lean` is green: the text of `s4/EmitCares.lean` without its two `#eval` lines, put in by a script, and in it `emit_is_ran`: the program that it prints as `chk` is the one of `wvc_ran`, by the kernel and no longer by a comparison of texts. And `old_zero`: the cell behind held 0 on the machine as it was. |
| CR10 | `attempts/Read1089Reds.lean`, two errors: the closed call with 0 behind the two cells, which is what the unchecked writer leaves (red at its last `decide`); the emitter's table with the length of `jcc` changed (red at the theorem that the two tables are one). |
