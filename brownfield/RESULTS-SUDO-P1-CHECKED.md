# RESULTS-SUDO-P1-CHECKED: the loop of CVE-2021-3156 compiled WITH bounds checks, on every input (row 1077)

Scored 2026-12-22 by the 327th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P1-CHECKED (75ea3ad4). The three files were written by the 326th head before any build. Three builds: bf-1436, two files green and the third red at two lines, bf-1437 green, bf-1438 the reds.
The function is sudo 1.9.5p1's loop, public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**In one sentence** (`p1c_ran`): compile the old loop with the compiler's bounds checks, put any bytes in `from`, and call it as `s4/` called it with any `size` and any k that is not 0: the machine comes back to its caller, and either the text that the loop writes fits `user_args` and is in it, or the status is FAULT;
and in both cases `from`, the 512 cells in front of `user_args` and any number of cells behind it, up to 2^20, hold what they held.

So on this program and in this model the overflow of the CVE does not happen, and nothing is asked of what the input says (only that it is not empty and has at most 2^20 cells, and that k is not 0). **It is not the bug mended.** On `\` NUL `a` NUL with k = 1 the machine returns as if all were well, with NUL `a` NUL in the buffer, and the right text is `\` NUL (`p1c_closed_wrong`).

With `p1_ran`, `p2_ran` and `p2j_ran` all four programs of `s4/RESULTS-S4-SUDO.md` now have a theorem from raw cells to raw cells.

## The theorems
| file | names | what they say |
|---|---|---|
| `Brownfield/S2B/CheckedEnd.lean` | `compile_x86_checked_mem`, `compile_x86_checked_fault`, `readback_cell_fault`, `fault_transfer` | names no program: a program compiled with checks ends with the source's answer and memory, or, where the source faults, in FAULT with the memory that the source had at that moment |
| `Brownfield/S2B/X86Uc.lean` | `p1c_done`, `p1c_fault` | the two ends for this loop, with any store around the two buffers |
| `Brownfield/S2B/RanUc.lean` | `p1c_ran`; `p1c_closed_fault`, `p1c_closed_wrong`; `p1c_prog` | the sentence above; two calls with no premise left; and that the program is the one that `s4/EmitSudo.lean` prints as `origchk` |

## Scores
| id | verdict | measured |
|---|---|---|
| OC1 | **HOLDS** | CheckedEnd.lean green at its first build (9 s); three builds of six. The printed names on propext, Classical.choice and Quot.sound at most |
| OC2 | **HOLDS** | the premises are those of `p1_ran` without its text and its room, and with one cell at least in `from` and in `user_args`; the number of cells behind that one asks about is a parameter, at least 1 and at most 2^20 |
| OC3 | **HOLDS** | 400 bytes and 56, those of the program without checks |
| OC4 | **HOLDS** | `p1c_closed_wrong` (k = 1) and `p1c_closed_fault` (k = 2) |
| OC5 | **HOLDS** | `s4/sudo_p1_checked.py`, `logs/sudo1077-checked-001.log`: 562 and 441 of the 1,003 inputs, 412 of the 441 covered (counted now; it was a subtraction in the pin). The first end as the theorem says on 562 of 562, the second on 412 of 412 |
| OC6 | **HOLDS, one of the three is weak** | bf-1438 `saltbuild EXIT=1`, three errors, at 14, 20 and 26 as pinned. The one at 20, the program without checks in the place of the one with them, was stopped by the recursion limit: a refusal, and no proof that the two programs differ |
| OC7 | **HOLDS** | no Lean file that was there before the pin is edited in this row (row 1079, in the same range of commits, added lines to two generated lists of names); no heartbeat limit is raised |

**The control of OC5.** The code WITHOUT checks, on the same 412 inputs: it returned normally each time, and on 393 of them a cell around `user_args` had changed.

**bf-1436's two errors** were one mistake made twice: a lemma was applied to a concrete store, a region of 512 cells, and to see whether two sides agree Lean unfolded it. Two lemmas over any store (`leftH`, `call_live`) say the same and unfold nothing.

## What it is not
- **What `user_args` holds at a FAULT is not said.** The loop has written in it by then (on 412 of 412), and a caller that reads it after a FAULT reads part of a text.
- **"Every other cell" is what the caller names:** cells of 8 bytes, in front of the buffer and behind it, and `from`. The program's own places, the environment, the stack, the result and the control block, are written.
- That the bytes in memory are this program is a test, not a theorem (SD1 and SD2 of `s4/RESULTS-S4-SUDO.md`). The machine is x86lean's model; the runs were under Rosetta 2, not on an x86-64 processor.
- FAULT ends the call with a status. What sudo should do then is not a question that is answered here.
- The loop in packed form, not sudo; T is tested, not proved; a cell of 64 bits holds one byte.
- Not yet read by another head (row 1080).
