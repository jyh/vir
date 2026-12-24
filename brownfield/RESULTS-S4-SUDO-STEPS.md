# RESULTS-S4-SUDO-STEPS: sudo's compiled unescape loop, its instructions counted against its proved bound (row 1043)

The predictions are PREDICTIONS-S4-SUDO-STEPS.md, pinned before the counter ran; its Addendum 1 (two shift rules) was written before any count was seen.

**In one line:** on 980 calls of the machine code with a size of at least 1, none takes more than the theorem's 19,271 + 19,187 Z, and the slowest input found takes 76 % of it. (That the bytes run are the
theorem's program is a comparison, not a theorem: Limits.)

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SZ1 | the interpreter leaves the processor's record | **HOLDS** | 1,009 of 1,009: the verdict, r13, both words of the answer, the room used in ENV and on the stack, every changed cell |
| SZ2 | no run with size at least 1 is above the bound | **HOLDS** | 0 of 980; 154,678,135 instructions in all 1,009 runs |
| SZ3 | the largest share is between 0.5 and 0.9, at an input with backslash pairs; the bound in the buffer's length is never the smaller one | **HOLDS** | 0.7633: one argument of 200 pairs of a backslash and a tab, 5,887,493 of 7,713,258. Of the 974 short inputs with a size of at least 1 the largest is 0.6377, the median 0.5554 |
| SZ4 | the test can fail | **HOLDS** | with half the rate 560 runs are above; with one byte of the code changed 40 of 40 records differ (the byte is in the first test of the room, and those runs end after 15 instructions: the last section) |

**What the slack is.** Along the backslash pairs each further cell of the arguments costs 14,670 instructions, and the bound charges 19,187: its rate is the price of the dearest single cell, a backslash
before a byte from 9 to 13, and the cell after it is cheaper. A bound that charges pairs would be nearer; nobody has stated one.

**What it is not.**
- A test on 980 calls, not a proof; the proof is `unesc_x86j_steps_z`. Of its premises at the runner's addresses, the layout is proved (`layU_ok`) and the start state was compared by a script on the
  1,003 short inputs and not on the six long ones; those on the code (where it is, and that its bytes are the model's program) are not proved (`s4/RESULTS-S4-SUDO-START.md`).
- Instructions, not time. The interpreter counts from the entry stub until the return address, and the theorem's steps are the x86 model's, one for each instruction.
- The hardened fixed loop only (`sudo-fixedj`), before the pass that shortens the code. The processor is Rosetta 2, not an x86-64 one.
- The 29 inputs with size 0 are run and compared (SZ1) and are not under the bound: no placed, well-formed store has a region of 0 cells (`sudo_size0`).

**Run it again:** `python3 -B s4/steps_sudo.py WORK`, about 20 seconds; no Lean. The table is `s4/S4-SUDO-STEPS.tsv`, one row for each input.

## After the non-author read (row 1044, 2026-12-21): SZ1 to SZ4 hold; the counts are right; six sentences corrected above
**A second count, by another decoder and other rules.** `s4/steps_sudo_llvm.py WORK` (after `steps_sudo.py WORK`; 13 s) translates LLVM's disassembly of the image, 60,757 instructions, to C by
rules written for the read. It leaves the processor's record on 1,009 of 1,009 inputs, and its count is the table's on 1,009 of 1,009. Both count from the entry stub until rip is the
return address, which is where the theorem's `R3 … (.done ws, m')` has it.

**What SZ1 sees of the two shift rules, and what it does not.** One wrong rule at a time in `steps_sudo.c`, all 1,009 inputs:

| rule | records that differ | counts that differ |
|---|---|---|
| shl one place short · sar one place short · the two exchanged · shl left out (each) | 627 | 805 |
| **sar as a shift that does not keep the sign** | **0** | **0** |

So the agreement with the processor does not vouch for the sign that `sar` keeps: 564 of the 20,330 `sar`s that are run have a value below 0, and no answer, cell or count depends on it. The rule is right by
the instruction's definition, and the second counter has it as a quotient rounded down; the counts do not rest on it.

**SZ4's changed byte is a weak control.** It is in the first `jb` of the main code, the test of the room in ENV; the mutant ends in RES after 15 instructions, before the loop. The table above is the control that
reaches the loop.

**What the slack is, measured.** By the second counter a tab costs 10,233 instructions, as every other plain byte tried does, and a backslash with a tab behind it 29,340 for the two. So the backslash costs about 19,107
(by the difference), where the bound charges 19,187 for every cell.

`s4/steps_sudo_llvm.py` was itself read by a non-author the same day (row 1047), rule by rule against the instruction set's definitions, and run again with the same figures.
