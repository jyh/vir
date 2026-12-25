# RESULTS-SUDO-BUFFER: where sudo's checked loop ends in FAULT, `user_args` holds what the loop had written, and nothing else in it is changed (row 1098)

Scored 2026-12-22 by the 334th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-BUFFER (201b159d). Three Lean runs: bf-1471, both files green at their first build; bf-1472, the probe; bf-1473, the reds.
The function is sudo 1.9.5p1's loop (CVE-2021-3156), public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**In one sentence** (`p1c_ran_full`): compile the old loop with the compiler's bounds checks and call it as `s4/` called it, with any bytes in `from`, any `size` and any k that is not 0: where it ends in FAULT, each cell of `user_args` holds the byte that the loop writes in that place, if it comes so far before it would leave one of the two buffers, and otherwise what the cell held.

The bounds are those of `p1c_ran`, word for word (`from` and `user_args` have 1 to 2^20 cells each, at the addresses of `s4/`), and the old end follows from the new one (`old_from_new`, `attempts/SudoFullProbe.lean`). With what that theorem has already, every cell of `from`, of `user_args`, the 512 cells in front of `user_args` and any number behind it, up to 2^20, is known after every such call, whether it returns or faults.

"What the loop writes" is a function on lists, `p1Pre l k`: it goes over the cells l of `from` as `p1Out` does, and stops where the loop has its k arguments or would read behind l. Where `p1Out` has a text, `p1Pre` is that text (`p1Pre_of_out`). So where the text is only too long, `user_args` is full with its first bytes (`too_long`, the same file).

A closed call, with no premise left (`p1c_closed_full`): `\` NUL `a` NUL in `from`, k = 2, four cells that hold 0x77. The backslash hides the first NUL, and the loop runs out of `from`. The status is FAULT, and the four cells hold 0, 97, 32 and 0x77: what it wrote, and one cell that it did not come to.

## How: the induction was there, and its post forgot the bytes
A FAULT of this loop is a refused access of one of two kinds: at the first cell behind `user_args`, or at the first cell behind `from`. The way of the c-ares writer (`RESULTS-CARES-BUFFER.md`: the run in a larger buffer goes on, and its index never falls) does not speak of the second kind, for there the loop does not return in a larger `user_args` either.
`fault3` (`SudoP1ExactUp.lean`, row 1068) goes over the cells of `from` up to the refused access and has at every step the bytes P written so far in the buffer. Its post said "some contents". `fault3P` is that induction with P kept: the steps and the four doors are used as they stand, and one lemma for each of `p1Out`'s cases was new for `p1Pre`.

## The theorems
| name | file | what it says |
|---|---|---|
| `p1Pre`, `p1Pre_of_out` | `Brownfield/SudoP1Pre.lean` | what the loop writes, for every input; where the loop has a text, it is that text |
| `p1u_fault_pre` | the same | the source language: where there is no text that fits, the run reaches a refused load of the first cell behind one of the two buffers, with the first bytes of `p1Pre` in `user_args`, as many as it has cells, and behind them what was there |
| `p1c_fault_full` | `Brownfield/S2B/RanUcFull.lean` | `p1c_fault` with the buffer, in the layout's terms |
| `p1c_ran_full` | the same | the first sentence, in raw cells |
| `p1c_closed_full` | the same | the closed call |
| `too_long` | `attempts/SudoFullProbe.lean` | a text that is too long: FAULT, and `user_args` full with its first bytes |

## Scores
| id | verdict | measured |
|---|---|---|
| SB1 | **HOLDS** | SudoP1Pre.lean green at its first build (bf-1471) |
| SB2 | **HOLDS** | the same run; the premises compared by a script |
| SB3 | **HOLDS** | the same run; and bf-1472 green: `old_from_new` has `p1c_ran`'s text for its statement |
| SB4 | **HOLDS** | the cells held 0x77 before |
| SB5 | **HOLDS** | bf-1473 `saltbuild EXIT=1`, three errors, at 124, 246 and 268 as the file has them: every cell said to hold a byte of `p1Pre`; each cell the next byte; a `p1Pre` that writes a backslash in the last cell |
| SB6 | **HOLDS** | `s4/sudo_p1_checked.py`: 412 of 412, and `user_args` is full on 392 of them (`logs/sudo1098-checked-001.log`). `user_args` starts as zeros there, so a written 0 does not show: with one byte fewer the judgement still holds on 19, moved by one cell on none. *Row 1099:* starting at a value that is no byte, so that each written cell shows: 412 of 412, one byte fewer on none, moved on none (`logs/sudo1099-checked-001.log`) |
| SB7 | **HOLDS** | two new files, two in `attempts/`; no heartbeat limit raised |
| SB8 (*row 1099*) | **HOLDS** | bf-1474 `saltbuild EXIT=0`: one sentence of each header changed, the statements and the axioms are what they were |
| SB9 (*row 1099*) | **HOLDS but for the axiom** | bf-1475 `saltbuild EXIT=0`: 1,554 strings, 6,216 calls, 5,340 of them refused at a read behind `from`; `pre_is_the_c` rests on propext, where "no axiom" was pinned |

## What it is not
- **The bytes need not be the right text's.** They are what the vulnerable loop writes. Where it has come to a hit of the bug and its write there was done, a NUL stands in the place where the right text has a backslash, in the closed call too. Of the 412 runs that is so on 292; on the other 120 the buffer holds the first bytes of the right text. 27 of these have the bug in their input: on 23 the loop has not come to it, and on 4 the write that is refused is that NUL (*row 1099*, counted; this page had it for every input with the bug; the 4: *row 1101*). A caller that reads `user_args` after a FAULT reads part of a text, and maybe of a wrong one. For packed arguments and the caller's room, *row 1100* says how far it is right (below).
- **Which access was refused is not said** at the machine; `p1u_fault_pre` has the two places, in the source language.
- `p1Pre` was held against a walk of the C text (546,840 walks, 0 differ) by the head who wrote both. *Row 1099:* another head held it against the C itself, compiled, with a page behind each buffer that cannot be touched: a Python copy of `p1Pre` on 322,214 calls at -O0 and the same at -O2, 0 differ (the script of that run is not in this folder), and the Lean `p1Pre`, by the kernel, on the 6,216 calls of `attempts/SudoP1PreCheck.lean` (`pre_is_the_c`, bf-1475). These are tests; the theorem ties `p1Pre` to T's term, and T is tested and not proved.
- The addresses are those of `s4/run_sudo.c`, and a buffer of no cell is outside. The machine is x86lean's model; a cell of 64 bits holds one byte. The loop is the packed form and not sudo.

## The price
3 to 5 Lean runs were pinned, the reds and the probe counted as one each. It took 3.

## Row 1100: how far a caller may trust it
Scored 2026-12-22 by the 336th vir head against addendum 2 of the predictions (0bd2fdbe). Two Lean runs: bf-1485, green at the first build; bf-1486, the reds.

**In one sentence** (`p1c_ran_args_full`, `Brownfield/S2B/RanArgsFull.lean`): pack any arguments, one at least, into `from`, with anything behind them, give `user_args` the room that sudo's caller computes, or more, and call the checked loop: if an argument ends in an unescaped backslash, then, at a FAULT and at a normal return alike, there is a place in `user_args` that holds a NUL where the right text has a backslash, and in front of it `user_args` holds the right text.
So the first cell that is wrong is that NUL. The premises are those of `p1c_ran_args` (`RESULTS-SUDO-P1-ARGS.md`), word for word, the bounds of 2^20 cells too, and the case of no such argument is as it was there: the right text.

A closed call (`p1c_args_closed_full`): `b\` and `a` in five cells that hold 0x77. The machine comes back, the first cell holds `b`, and the second a NUL where the backslash should be. *Row 1103:* both ends occur under these premises, by two closed calls of an older file (`RanUc.lean`): `\` and `a` in four cells end in FAULT (`p1c_closed_fault`), and `\` alone, with `a` and a NUL behind it, returns (`p1c_closed_wrong`).

**How:** `p1c_ran_full` has the bytes at a FAULT as `p1Pre`, and at a return the text is `p1Pre` too. So one lemma on lists serves both ends (`pass_pre_hit`): what the loop writes and the right text go together up to the first hit. Nothing new of the machine.

| id | verdict | measured |
|---|---|---|
| SB10 | **HOLDS** | bf-1485 `saltbuild EXIT=0`, the first build |
| SB11 | **HOLDS** | compared by a script, by tokens: the premises are equal, and the end differs in the second arm only |
| SB12 | **HOLDS** | in the same build |
| SB13 | **HOLDS** | `s4/sudo_p1_checked.py`, `logs/sudo1100-checked-001.log`: 300 calls with the bug, FAULT on 254; on all 300 the first wrong cell holds a NUL where the right text has a backslash; the control, the cell behind it, on none. *Row 1103:* that control could not fail: behind the backslash of a hit the right text has a space or its last NUL, whatever the machine holds. Two that can: with a 1 in the place of the NUL the judgement holds on none of the 300, and with another value in the cell in front of it on none of the 277 that have one (`logs/sudo1103-checked-001.log`) |
| SB14 | **HOLDS** | bf-1486 `saltbuild EXIT=1`, three errors, at 72, 79 and 111 as written there: the place itself said to be right too, once at each end; and an argument that is hit read as one that is not |

2 to 5 Lean runs were pinned. It took 2.
**What it does not say:** where the place is, but by the right text; a caller who does not read the arguments again cannot tell this NUL from one that ends a text. Nor what stands behind it: that is `p1Pre`'s, and it is no part of the right text. *Row 1103:* read by another head the same day (5db845ac..db449a3d): the premises are `p1c_ran_args`'s by that head's own compare, and the theorem says what this section says; no score changes.

*Row 1098 and its page were read by another head the same day (row 1099, 5f58af06..ef581971): the theorems say what this page says of them, no score changes; the sentences marked row 1099 are from that read, and two more Lean runs.*
