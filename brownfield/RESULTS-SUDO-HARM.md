# RESULTS-SUDO-HARM: the overflow of CVE-2021-3156 as a theorem about machine code: on one call, the packed unescape loop of sudo 1.9.5p1 compiled WITHOUT bounds checks returns as if all were well, with two bytes behind its buffer (row 1106)

Scored 2026-12-22 by the 338th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-HARM (138d8281). Three Lean runs: bf-1496, a trace; bf-1497, the theorem, green at the first build; bf-1498, the reds.
The loop is sudo 1.9.5p1's, public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**In one sentence** (`cve_2021_3156_pair`, `Brownfield/S2B/SudoHarm.lean`): on one machine state, with the arguments `\` and `a` packed in four cells, the string `bc` right behind them, and a `user_args` of the four cells that sudo's caller computes, the program that the compiler makes without checks comes back with the status of a normal return and the two cells behind `user_args`, 0x77 before, hold 99 and 0; the program that it makes of the same source with checks comes back with the status FAULT, and they hold 0x77.

It is ONE closed call, and it has no premise left. The machine is x86lean's model, a cell is a 64-bit word that holds one byte, and the program is the compiler's output for the term that this layer's translator makes of clang's -O0 IR.

| | the status | `user_args`, four cells | the two cells behind it |
|---|---|---|---|
| before the call | | 0x77 in each | 0x77, 0x77 |
| without checks (`p1_closed_behind`) | 0, a normal return | 0, 97, 32, 98 | **99, 0** |
| with checks (`p1c_closed_behind`, from `p1c_ran_full`) | 1, FAULT | not said here | 0x77, 0x77 |

The 98 and the 99 are the `bc` from behind the arguments: the backslash hides the NUL that ends its argument, so the loop takes one string more than the buffer was sized for.

## This is the packed loop, and sudo's own does something else here
This layer's loop walks its strings packed in one buffer and counts them (`object-SUDO/extract_d6.py`); sudo's starts each argument at its own pointer. With the bug the two can differ (`s4/RESULTS-S4-SUDO.md`, Limits): where an argument before the last one ends in an unescaped backslash, for then the packed loop has gone past the start of the next. (*Row 1105,* `s4/harm_in_c.py`, `logs/harm1105-001.log`: that is so on 237 of the 371 inputs of `s4/` with the bug, and the cells differ on 234 of them; where only the last argument has it, they are the same on all 134.) On these arguments sudo's own header gives 0, 97, 32, 97, 0 (`attempts/sudo_own_header.c`, the loop's text from the upstream file, run in one arena): it overflows as well, by one zero, and the `bc` is not read. So the theorem shows the kind of harm, on the program that this layer compiles; the two bytes are not what sudo itself would write for this command line. *Row 1105:* with the arguments the other way round, `a` and `\`, they are: both headers give 97, 32, 0, 98 and behind the buffer 99, 0. That call is a theorem too: row 1109, the last section.

## How
By row 1104's way (`RESULTS-CARES-HARM.md`): the compiler's word machine with loads and stores that ask for a LIVE address and no bound. `sim_storeU`, `sim_loadU` and `runU_sim` name no program and are used as they were. New are the machine `cpuS`, its store of five regions, the proof that the thirteen cells of the test are live in the layout (`roomS_ok`), and the kernel's run (`run_end`).
The trace (`logs/bf-1496.log`): 16 accesses out of their buffer, ten loads behind `from`, three loads and three stores behind `user_args` (99; a space; the NUL in the space's place), and the end at step 391. The end was worked out by hand and written into the trace's file before it ran. That is a print and no theorem.

## Scores
| id | verdict | measured |
|---|---|---|
| SH1 | **HOLDS** | bf-1497 `saltbuild EXIT=0`, on propext, Classical.choice and Quot.sound |
| SH2 | **HOLDS** | the same build |
| SH3 | **HOLDS** | the first build; 0.80 GB, 15 seconds; no Lean file that was there is edited |
| SH4 | **HOLDS** | bf-1498 `saltbuild EXIT=1`, three errors, at 26, 57 and 81 as written there, each the kernel's refusal: the first cell behind said to be 0x77 still; the bound back in the store; the test without the thirteenth cell |

3 to 6 Lean runs were pinned. It took 3. Before the first build `tools/prebuild.py` found a name that would have meant another store (`stR`).

## What it is not
- **One call.** Nothing is proved of other arguments, other strings behind them, or a buffer of another size. The call is not one of the 1,003 inputs of `s4/`, so the 324 of them with the bug on which the C leaves its memory are tests as before. That suite's copy of the C (`c_orig` in `s4/sudo_test.py`), asked for this call, gives the cells of the theorem, 99 and 0 behind the buffer among them; and so do the bytes of `s4/image/sudo-orig`, while those of `sudo-origchk` end in FAULT with nothing written behind it (*row 1105*, HC3 of `s4/harm_in_c.py`).
- The second and third red show that the run does not come to its end; that it stops at a store behind `user_args` follows from the trace.
- Nothing is said of what the two bytes do to whatever lies behind the buffer, and nothing here runs a command or gains a right.
- "Comes back" is: there is a number of steps after which the machine is at its caller's address with these cells. (*Row 1105:* on this machine nobody has written the status cell before the call, and an unwritten cell reads 0, so on this call the 0 alone does not show a write; `lower3u_runs` gives it for any machine.)

## Row 1109: the call on which sudo's own header writes the same bytes
Scored 2026-12-22 by the 339th vir head against addendum 1 of the predictions (1f4abd39). Two Lean runs: bf-1499, the theorem, green at the first build; bf-1501, the reds.

**In one sentence** (`cve_2021_3156_pair_last`, `Brownfield/S2B/SudoHarmLast.lean`): with the same two arguments the other way round, `a` and `\`, and `bc` right behind them, on a machine whose status cell holds a pattern before the call, the program that the compiler makes without checks comes back with a 0 in that cell and with 99 and 0 in the two cells behind `user_args`, 0x77 before; the program with checks comes back with the status FAULT, and they hold 0x77.

| | the status | `user_args`, four cells | the two cells behind it |
|---|---|---|---|
| before the call | 0xA5A5A5A5A5A5A5A5 | 0x77 in each | 0x77, 0x77 |
| without checks (`p1_closed_last`) | 0, a normal return | 97, 32, 0, 98 | **99, 0** |
| with checks (`p1c_closed_last`) | 1, FAULT | not said here | 0x77, 0x77 |

Here only the last argument ends in the backslash, so the packed loop has not gone past the start of another one, and the loop with sudo's own header, run in C on this call, leaves the same cells (HC3 of `s4/harm_in_c.py`; HC2 has the two agree on all 134 inputs of `s4/` of this kind). **That the two agree is a test. The theorem is of the packed loop, as above.**

| id | verdict | measured |
|---|---|---|
| SH5 | **HOLDS** | bf-1499 `saltbuild EXIT=0`, on propext, Classical.choice and Quot.sound |
| SH6 | **HOLDS** | the same build |
| SH7 | **HOLDS, its memory not measured** | the first build, about a minute with `CaresHarm.lean` in it |
| SH8 | **HOLDS** | bf-1501 `saltbuild EXIT=1`, three errors, at 26, 43 and 77 as written there: the first cell behind said to be 0x77 still; `bd` behind the arguments with the end of `bc`, so the 99 is the caller's byte from there; the status cell said to hold its pattern still |

2 to 4 Lean runs were pinned. It took 2. What it is not: as above, one call. *Read by the 340th vir head, who did not write it (row 1110): the file is `SudoHarm.lean` with the two arguments exchanged and the pattern in the status cell, by a diff; nothing to correct.*
