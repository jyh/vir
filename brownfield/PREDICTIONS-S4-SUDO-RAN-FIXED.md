# PREDICTIONS-S4-SUDO-RAN-FIXED: the two FIXED programs at the addresses where their code was run (row 1075)

Written 2026-12-22 by the 324th vir head, on local branch `brownfield-p1dom`, before any build of the objects below, and before row 1074's files, on which they stand, have been built. `p1_ran` (row 1072) is the theorem about the old loop's code at `s4/run_sudo.c`'s addresses, from raw cells to raw cells.
`s4/` ran two more programs of the fixed loop: the plain one (`fixed`) and the hardened one (`fixedj`). The row stops at 6 builds.

## The objects
1. `Brownfield/S2B/RanUv.lean`: `p2_ran`, the plain program. The layout, the store, `Called` and the table of lengths are RanUp.lean's, imported. New: the premises on the code, and the end, which has two forms, `user_args` or NULL. `p2v_prog`: the program that EmitSudo.lean prints as `fixed` is this one.
2. `Brownfield/S2B/RanUj.lean`: `p2j_ran`, the hardened one, by `tools/mk_ran_uj.py` from 1.
3. `s4/sudo_p2_covered.py`: the machine code of `s4/`, both programs, on the inputs that the theorem covers, against the theorem's cells, with `user_args` filled with 0x77 before the call, so that a 0 that is written shows.
4. `attempts/RanUvRed.lean`.

## Predictions
| id | prediction |
|---|---|
| RF1 | 1 and 2 are green within 4 builds in all; the row within 6. Each printed name on propext, Classical.choice and Quot.sound at most. |
| RF2 | The hardened theorem asks nothing more than the plain one: its premise that the cells of `from` are bytes is met by l, a list of bytes. |
| RF3 | One premise is new against `p1_ran`: `user_args` has at least one cell. (There a text that fits says so. Here a `size` of 0 is a safe run that returns NULL, and no store has an empty region.) |
| RF4 | Closed calls, no premise left, on `p1_ran_closed`'s own machine (`\` NUL `a` NUL, k = 1): with `size` 2 the answer is 1, 0 and `user_args` starts 92, 0, where the old loop left 0, 97, 0; with `size` 1 the answer is 0, 0 and the first cell is 92. |
| RF5 (it can fail) | Of the 1,003 inputs of `s4/` the theorem covers 974, all but the 29 with `size` 0: 823 return `user_args` and 151 NULL; 366 have the bug's input, 58 of them among the NULLs. On each of the 974 both programs leave the theorem's cells and no other change that the runner sees. |
| RF6 | Reds, one error each: 0, 97, 0 for the fixed program on the closed call; the answer 1 for the run that returns NULL; `p2_ran` with `user_args` of no cell. |
| RF7 | No Lean file that is there now is edited and no heartbeat limit is raised. |

*The counts of RF5 were computed from the spec and the list of inputs, with no machine code run, before this page was committed. That both programs do on all 1,003 inputs what the fixed C does is an old result (SD3 and SD8 of `s4/RESULTS-S4-SUDO.md`), with zeros in `user_args`; so what can fail is the count and the 0x77 run.*

## What would show it wrong
`by_kernel` on the hardened program's size, whose code is twice the plain one's (60,757 instructions). And the two forms of the end: the answer's two words have to come out of one relation whose value is an `if`.
