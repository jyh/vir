# RESULTS-S4-SUDO-RAN-FIXED: the theorems about the two FIXED programs, at the addresses where their code was run (row 1075)

Scored 2026-12-22 by the 325th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-S4-SUDO-RAN-FIXED (a468a468; Addendum 1 before any build). RanUv.lean but for its last part was written by the 324th head. Four builds: bf-1429 and bf-1430 red at `p2_ran`, bf-1431 green, both files, bf-1432 the reds.

**In one sentence** (`p2_ran`, the plain program; `p2j_ran`, the hardened one): put l in the cells of `from`, set the registers and the control block as `s4/run_sudo.c` sets them and call the program at 0x200000000000; wherever the source is safe, the machine comes back to its caller with the status of a normal return, the answer
is `user_args` with the text in it and its last byte made a NUL, if the k arguments come to their end inside of the room, else NULL with the first `size` bytes of the text; the cells behind what is written hold what they held, and l is still in `from`.

**The same without a spec in it** (`p2_ran_args`, `p2j_ran_args`, `Brownfield/S2B/RanArgs.lean`, row 1076): let `from` hold any arguments, each a list of bytes without a NUL and with a NUL behind it, and then anything; let k be their number and `size` at least the bytes that they take, as sudo's caller computes it, and at most the cells of `user_args`.
Then the machine comes back with `user_args`, and in it stand the arguments without their escapes, a space between each two, and a NUL at the end. An argument that ends in a backslash is no exception. 803 of the 1,003 inputs of `s4/` are such calls, 300 of them with the bug's input.

With `p1_ran` (`RESULTS-S4-SUDO-RAN.md`) three of the four programs of `s4/RESULTS-S4-SUDO.md` now have a theorem from raw cells to raw cells. The fourth is the old loop with the compiler's checks. *(It has one since the same day: `p1c_ran`, `RESULTS-SUDO-P1-CHECKED.md`.)*

## What is asked
| premise | |
|---|---|
| `Called l Lu ret0 s` | the machine at the call, as in `p1_ran`: the numbers are `run_sudo.c`'s, and nothing is asked of what is in `user_args` |
| `ilen` gives each instruction 1 to 15 bytes | `s4/EmitSudo.lean`'s table does |
| `size` and k in the signed 64-bit range, k not 0 as a word; l bytes; l and Lu at most 2^20 | |
| Lu at least 1 | new against `p1_ran`: a `size` of 0 is a safe run that returns NULL, and the model has no region of no cell |
| `p2Out l k = (S, dn)` and `Safe` | done and S at most Lu long, or `size` less than the length of S and at most Lu |

The hardened theorem asks for the same and nothing more: its program wants the cells of `from` to be bytes, and l is a list of bytes (`ffL_byte`).

**Closed calls, no premise left,** `from` holding `\` NUL `a` NUL, k = 1, at s4/'s lengths and addresses, each for both programs:

| `size` | answer | `user_args` starts with | |
|---|---|---|---|
| 2 | 1, 0 | 92, 0, and the third cell holds the 0x77 that it held | `p2_ran_closed`, `p2j_ran_closed`. The old loop's code left 0, 97, 0 here (`p1_ran_closed`) |
| 1 | 0, 0: NULL | 92, and the second cell holds the 0x77 that it held | `p2_ran_null`, `p2j_ran_null` |

*(Row 1076, in `attempts/Read1076Probe.lean`: k = 3 and `size` 3, so that an argument is missing and the room runs out first: NULL, with 92, 32, 97, and the fourth cell as it was, `ran_missing` and `ranj_missing`. And in `RanArgs.lean` a call with the `size` and the k that sudo's caller computes, 4 and 2, with the arguments `\` and `a`: 92, 32, 97, 0, `p2j_args_closed`.)*

**The programs that were printed are these** (`p2v_prog`, `p2j_prog`): what `s4/EmitSudo.lean` prints as `fixed` and as `fixedj` is the theorems' program, at every `size` and k. Its text of `low` is copied, and the generator refuses if the copy is not the text. *(Row 1076: the same text means the same program only if its names mean the same, and the copy stands under other `open` lines. With the text under the emitter's own `open` line the two are equal by definition: `low_same`, `prog_fixed`, `prog_fixedj`.)*

## The runs (`s4/sudo_p2_covered.py`, `s4/logs/sudo1075-covered-001.log`, half a minute)
Of the 1,003 inputs of `s4/`:

| | all | with the bug's input |
|---|---|---|
| **covered, `user_args` returned** | 823 | 308 |
| **covered, NULL returned** | 151 | 58 |
| not covered: `size` is 0, and with it `user_args` here, which has `size` cells | 29 | 5 |

- On each of the 974, each program leaves the theorem's answer and cells, and no other change that the runner sees; once with `user_args` full of 0x77 before the call and once with zeros, so that a byte that is the filling shows in the other run.
- Controls: with the other answer the test passes on none; with the last written byte left out, on none of those where it shows.
- **On each of the 1,003 the k arguments are there.** So a second set was run, which was not pinned (Addendum 2): one argument more than there is, with a `size` one less than the text, the largest that is safe. The room runs out first and the answer is NULL: 1,003 of 1,003 on each program, with both fillings.

## Scores
| id | verdict | measured |
|---|---|---|
| RF1 | **HOLDS** | both green at the third build of the row; 4 builds of 6. The ten printed names on propext, Classical.choice and Quot.sound at most |
| RF2 | **HOLDS** | the two statements are the same 308 tokens; what differs is the program behind the name `PR` in each file |
| RF3 | **HOLDS** | `0 < Lu`. The other premises that differ from `p1_ran`'s are the text and its domain |
| RF4 | **HOLDS** | the four closed calls above |
| RF5 | **HOLDS** | 974, 29, 823, 151, 366, 58, as pinned; 974 of 974 on each program |
| RF6 | **HOLDS** | bf-1432: three errors, at 17, 23 and 28, each of the kind pinned |
| RF7 | **HOLDS for this row** | its own files are new, and no heartbeat limit is raised. Three Lean files of row 1074 that were there at the pin changed after it, by that row: one import line in each of the two source files (the cure of bf-1426), one comment in its reds |

**The two red builds,** neither about the program. bf-1429: `stR` was taken for another lemma of the same name that stands directly in `Brownfield`, which goes before a name that is opened; `layU` and `layU_ok` would have been next. `tools/open_census.py` finds all three in a second, and it was not run before the build.
bf-1430: `decide` on the length of a list whose first entry is an `if` over variables.

**Row 1093 (the 332nd head, the same day): closed calls on a memory that reads as 0.** `cpu0`, the machine of ten closed calls on these loops, had nothing written in the cells of `user_args`, and they read as 0 (`old_zero`). A NUL in the buffer, or a cell "as it was", did not show there whether it was written. The general theorems were not touched by it: they speak of whatever stands in those cells. `cpu0` now has 0x77 in the four cells and in the one behind them. Five calls say the number (`p2_ran_closed`, `p2_ran_null`, their two hardened twins, `p1c_closed_fault`); five keep their text, and their NULs are now written ones (`p1_ran_closed`, `p1c_closed_wrong`, `p1c_args_closed`, `p2j_args_closed`, `p2j_args_closed_steps`). The probes and reds in `attempts/` that name `cpu0` were run on the machine as it was, and are left so.

| id | verdict | measured |
|---|---|---|
| RF8 | **HOLDS** | bf-1461 green at its first try |
| RF9 | **HOLDS** | the same build: RanArgs.lean, RanArgsUc.lean, RanUjSteps.lean, RanEvc.lean and CaresName.lean are green with no change |
| RF10 | **HOLDS** | bf-1462 `saltbuild EXIT=1`, three errors, at 20, 36 and 54 as pinned; `old_zero` without one |

## What it is not
- **That the bytes in memory are this program is a test, not a theorem** (SD1 and SD2 of `s4/RESULTS-S4-SUDO.md`: the images decode to the instructions that Lean printed).
- **The machine is x86lean's model.** The runs were under Rosetta 2, which is not an x86-64 processor.
- Where the source is not safe it says nothing. None of the 1,003 inputs is such a one.
- The number of steps is not given *(given since the same day, for the hardened program: `RESULTS-STEPS-P2-ANY.md`)*. Of memory outside the two buffers nothing is said but the status and the two words of the answer.
- The loop in packed form, not sudo; T is tested, not proved; a cell of 64 bits holds one byte. The answer is the compiler's two words and not an address in a register.
- *Read by another head the same day (row 1076): the statements hold, the runs are the same line for line, and no score changes. A `size` of 0 is inside of the theorems where `user_args` has a cell (`ran_size0`). `RanArgs.lean` is the read's own and has not been read by another head.*
