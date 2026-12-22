# RESULTS-S4-SUDO-STEPS: sudo's compiled unescape loop, its instructions counted against its proved bound (row 1043)

The predictions are PREDICTIONS-S4-SUDO-STEPS.md, pinned before the counter ran; its Addendum 1 (two shift rules) was written before any count was seen.

**In one line:** on 980 calls of the machine code to which the theorem's bound of 19,271 + 19,187 Z applies, none takes more, and the slowest input found takes 76 % of it.

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SZ1 | the interpreter leaves the processor's record | **HOLDS** | 1,009 of 1,009: the verdict, r13, both words of the answer, the room used in ENV and on the stack, every changed cell |
| SZ2 | no run with size at least 1 is above the bound | **HOLDS** | 0 of 980; 154,678,135 instructions in all 1,009 runs |
| SZ3 | the largest share is between 0.5 and 0.9, at an input with backslash pairs; the bound in the buffer's length is never the smaller one | **HOLDS** | 0.7633: one argument of 200 pairs of a backslash and a tab, 5,887,493 of 7,713,258. Of the 1,003 short inputs the largest is 0.6377, the median 0.5554 |
| SZ4 | the test can fail | **HOLDS** | with half the rate 560 runs are above; with one byte of the code changed 40 of 40 records differ |

**What the slack is.** Along the backslash pairs each further cell of the arguments costs 14,670 instructions, and the bound charges 19,187: its rate is the price of the dearest single cell, a backslash
before a byte from 9 to 13, and the cell after it is cheaper. A bound that charges pairs would be nearer; nobody has stated one.

**What it is not.**
- A test on 980 calls, not a proof; the proof is `unesc_x86j_steps_z`. The premises of that theorem are not proved at the runner's addresses (RESULTS-S4-SUDO.md, its limits).
- Instructions, not time. The interpreter counts from the entry stub until the return address, and the theorem's steps are the x86 model's, one for each instruction.
- The hardened fixed loop only (`sudo-fixedj`), before the pass that shortens the code. The processor is Rosetta 2, not an x86-64 one.
- The 29 inputs with size 0 are run and compared (SZ1) and are not under the bound: no store has a region of 0 cells.
- No non-author has read this page or `s4/steps_sudo.py`.

**Run it again:** `python3 -B s4/steps_sudo.py WORK`, about 20 seconds; no Lean. The table is `s4/S4-SUDO-STEPS.tsv`, one row for each input.
