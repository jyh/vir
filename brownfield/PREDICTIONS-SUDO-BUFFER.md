# PREDICTIONS-SUDO-BUFFER: what `user_args` holds when sudo's checked loop ends in FAULT, the price and the pins (row 1098)

Written 2026-12-22 by the 334th vir head, on local branch `brownfield-p1dom`, before the first build of any of it.
The function is sudo 1.9.5p1's loop (CVE-2021-3156), public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**What is missing.** `p1c_ran` says of a call that ends in FAULT that `from` and the cells around `user_args` are as they were, and nothing of `user_args`. In the runs the loop had written in it, on 412 of 412.

## What was found by looking first
- **Rising.lean's reading is not the way.** It says no to this loop, at one block: the end writes its NUL one cell BACK, at the index less 1 (written in Python as the Lean has it, with the c-ares writer as its control). Two operations stand in front of the call as well, which `ckP` does not take. Both could be mended. But a FAULT at a read behind `from` would stay outside: there the run does not return in a larger buffer either, and `small_fills` speaks of nothing else.
- **There are such FAULTs.** Of the 412 runs, 383 are refused at a write, with `user_args` full, and 29 at a read behind `from`; of these 20 leave a part of the buffer as it was.
- **The induction that is there knows the answer and forgets it.** `fault3` (SudoP1ExactUp.lean) goes over the cells of `from` up to the refused access, with P, the bytes written so far, in the buffer at every step. Its post says "some contents". With P kept in the post the same steps give both kinds of FAULT, and no second run is looked at.

## The sentence to prove
`p1Pre l k` is what the loop writes, in order, until it has its k arguments or would read behind the cells l: a list for every l and k, by `p1Out`'s own recursion.
**Call the checked loop as in `p1c_ran`. Where it ends in FAULT, cell i of `user_args` holds the i-th byte of `p1Pre`, if there is one, and otherwise what it held.** So every cell of the two buffers and around them is known after every call.
In front of the first build `p1Pre` was held against a walk of the C text: every list of 1 to 6 cells over five bytes, k from 1 to 4, rooms from 1 to 7, 546,840 walks, 0 differ. A test, by the head who wrote both.

| id | prediction |
|---|---|
| SB1 | `Brownfield/SudoP1Pre.lean`: `p1Pre_of_out` (where `p1Out` has a text, `p1Pre` is that text), `fault3P`, `p1u_fault_pre`; green in at most two builds, on propext, Classical.choice and Quot.sound at most. |
| SB2 | `p1c_fault_full`: the premises of `p1c_fault`, word for word, and the cells of `user_args` at the machine. |
| SB3 | `p1c_ran_full`: the premises of `p1c_ran`, word for word, and its end with the clause above in the FAULT case; the old end follows from the new. |
| SB4 | A closed call: `\` NUL `a` NUL, k = 2, four cells that hold 0x77: FAULT at a read behind `from`, and the cells hold 0, 97, 32 and 0x77. |
| SB5 | Three reds, each at a place that is written into the file before its run: every cell said to hold a byte of `p1Pre`, none left as it was; the bytes moved by one cell; a `p1Pre` that writes a backslash that stands in the last cell. |
| SB6 | The runs of `s4/`, judged with `user_args`: 412 of 412. *Known:* the walk gave that before this pin. |
| SB7 | No Lean file that was there is edited, no heartbeat limit raised. |

**Price:** 3 to 5 Lean runs, the reds and the probe counted as one each; a stop at 7, and after the third build of SudoP1Pre.lean.

## What would show it wrong
- A door (blocks 3, 5, 9, 10) that is reached with something else in the buffer than P. The steps say it is P; the post never asked.
- A byte that is read as another when `from` holds a cell that is no byte: `p1c_fault` speaks of any cells, `byt` takes them modulo 256, and `p1Pre` is over the same list as `p1Out`.
