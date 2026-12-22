# PREDICTIONS-S4-SUDO-RAN: the theorem at the addresses where the code was run (row 1072)

Written 2026-12-21 by the 322nd vir head, on local branch `brownfield-p1dom`, before any build of the object below. `p1_x86_any_out_reaches` (row 1068) says what the code of the old loop of sudo 1.9.5p1 writes, under premises on the layout, the code and the store. `s4/RESULTS-S4-SUDO-START.md` proves the one on the layout at the addresses of
`s4/run_sudo.c` and says "the code premises stay open". They are five: the program's length, canonical code addresses, two needs of the result buffer, the stub's return point. So a stranger has had to take on trust that the theorem speaks of the runs.

## The claim (`p1_ran`)
In words that name no store, no layout and no term but the program: let l be a list of bytes, k and `size` any numbers in the signed 64-bit range, k not 0. Let S be the text that one pass over l gives for k arguments (`p1Out l k = some S`), and let `user_args` have Lu ≥ |S| cells; l and Lu are at most 2^20. Let the machine
be as `run_sudo.c` sets it up: `rip` at 0x200000000000 and the program there; r14, rbx, r12, rsp; the return address; the two bounds in the control block; the four argument words; and l in the cells of `from`. **Nothing is asked of what is in `user_args`.** Then after some number of steps
- it is back at the return address with the stack as a return leaves it, the status is "done", and the answer is the two words 1 and 0;
- the first |S| cells of `user_args` hold S with its last byte made a NUL, the cells behind them what they held before, and the cells of `from` hold l.

The program is the lowering of `eTyUp size k` at that base for ANY table of lengths in which each instruction has 1 to 15 bytes. EmitSudo.lean's table is one: its text is copied by a script, and `ilen_ok` says so.

## The object
`Brownfield/S2B/RanUp.lean`: the five premises on the code for every `size`, k and such a table (BytesBound.lean's generic bound, and `by_kernel` with `size`, k and the table left as variables); the layout, whose text a script copies from `s4/SudoStart.lean`; a store with any two regions; the call from raw cells; `p1_ran`; `p1_ran_bug`, the same at
l = `\` NUL `a` NUL, k = 1; a closed machine that meets the premises. `attempts/RanUpRed.lean`.

## Predictions
| id | prediction |
|---|---|
| RN1 | Green within 4 builds; the row stops at 7. Each printed name on propext, Classical.choice and Quot.sound at most. |
| RN2 | The five premises on the code hold with `size`, k and the table free: no instance is computed, and the kernel's time for them is under 30 s in all. |
| RN3 | A closed machine meets `Called` at l = `\` NUL `a` NUL and `user_args` of 4 cells, so the theorem is not empty; there it gives 0, 97, 0 where the right text is 92, 0. |
| RN4 | Nothing new is needed of the layout: `layU_ok`'s text goes through as it stands. |
| RN5 (it can fail) | Reds, one error each: a table with an instruction of 16 bytes; the same claim with the fourth argument word missing from the premises; 92 in the first cell of the closed call. |
| RN6 | No Lean file and no tool that is there now is edited; no heartbeat limit is raised. |

## What it will still not say
That the bytes of `s4/image/` decode to this program is the test SD1 (28,886 of 28,886, by XED), and that two calls' programs differ in two constants only is SD2. That the machine was as `Called` says is the check of row 990 (1,003 of 1,003). The processor is Rosetta 2, the theorem's is x86lean's model.

## Addendum 1 (2026-12-21, the 323rd head; before any build of the object or of the reds)
`attempts/RanUpRed.lean`, three errors and no fourth: 12 (NR1), `decide` on the false `16 ≤ 15`; 16 (NR2), a type mismatch at the fourth argument word; 21 (NR3), `decide` on the false `0 = 92`.
NR1's text is changed here, before its first build: its two `decide`s stood at goals that still had the bound variable in them, and `decide` refuses such a goal whether it is true or false. It would have been red for a reason that is not the pinned one, and twice.
