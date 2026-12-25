# RESULTS — sudo's CVE-2021-3156, the original and the fix, as bytes, run (row 987)

The predictions are `PREDICTIONS-S4-SUDO.md`, pinned at c592d6f4 before either program was printed; its addendum is pinned at 69b8ef4a, after a non-author read and before what it adds was run.
This page scores them. Nothing proved is edited.

**In one line:** the loop of sudo 1.9.5p1 that had the bug, taken from C through our compiler to machine code, writes behind its buffer on 163 of the first 603 inputs, the same cells as its C, and
reports success; the loop of 1.9.5p2 never does; and the original compiled with the compiler's bounds checks stops on every input where the C leaves its memory.

## The bug, in two lines
The loop joins a command's arguments into one buffer, whose size the caller has computed. An argument that ends in a single backslash makes the loop step over the argument's end, so it goes on copying
what lies behind, and behind the buffer's end too. It has been public and fixed since January 2021.

## What was run, and what is proved of it
Every theorem here is about runs that finish, in the Lean model of x86, and each allows one other end: out of room. **Nothing here proves that a loop finishes.** *(Later on 2026-12-19: both are proved, that it finishes and that it does not run out of room; for the old loop only away from the bug. `RESULTS-TOTAL-OF.md`. On 2026-12-21 also where an argument has the bug and the text fits, with what the loop then writes, for the old loop's hardened term, whose code is not among the four programs run here (`RESULTS-SUDO-P1-EXACT-J.md`), and for the original as it was run: `RESULTS-SUDO-P1-EXACT-UP.md`.)*

| program | from | at the machine, a theorem gives | instructions | checks |
|---|---|---|---|---|
| fixed | the C of 1.9.5p2 | the returned pointer (`unesc_x86`). That the bytes are right and nothing outside is touched is proved for the term (`unesc_packed_value`), not for the machine. *(12-22: and every cell of both buffers, wherever the source is safe: `p2_x86_any_out`, `../RESULTS-SUDO-P2-EXACT-C.md`)* | 58,477 | no |
| fixedj | the same, hardened | the returned pointer **and every cell of the buffer** (`unesc_x86j_out`). *(12-22: the same as above, `p2_x86j_any_out`)* | 60,757 | no |
| original | the C of 1.9.5p1 | the returned pointer, where no argument has the bug and the result fits in `size` (`unesc_p1_x86_value`). Refuted, for the term, on V1 and V2. *(12-21: and every cell of both buffers, wherever the text that the loop writes fits, the right one or not: `p1_x86_any_out`)* | 28,886 | no |
| original, checked | the same term | nothing here: the compiler's general theorem says that a bad access ends in FAULT, in OVF or out of room, and it was not applied to this term *(since 2026-12-22 it is: `p1c_ran`, on every input, with what is around the buffer: `RESULTS-SUDO-P1-CHECKED.md`)* | 28,974 | yes |

*(Added 12-21, row 1070: "the returned pointer" in this table is the compiler's form of it, two words: 1 for `user_args` and 0 for NULL, then the offset in the buffer, 0 on every run. It is not an address in rax, and no C caller could call these programs as they stand.)*

On the packet's input V2, the arguments `\` and `x` with `AAAA` behind them, the buffer has 4 cells. The original writes `A A A` and a zero into the four cells after it. The two fixed ones write nothing there. The
checked original stops.

## The predictions, scored
1,003 inputs: V1, V2, V3 and 600 random ones, with the size that sudo's caller computes; 200 with a smaller size; 200 with characters from all of 1 to 255. 371 have the bug.

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SD1, SD7 | each image decodes to the instructions that Lean prints | **HOLDS** | 58,477, 60,757, 28,886 and 28,974, every one equal |
| SD2, SD7 | two calls' programs differ only in the constants size and k | **HOLDS** | 90 pairs for each of the four programs, compared by Lean |
| SD3, SD8 | both fixed programs do what the fixed C function does, and nothing outside the buffer changes | **HOLDS** | 1,003 of 1,003, each |
| SD4 | without the bug, and with the caller's size, the original does what the fixed one does | **HOLDS** | 503 of 503 |
| SD5 | where the C original writes behind the buffer, the compiled one writes the same cells | **HOLDS** | 422 of 422, up to 28 cells behind; on all 1,003 inputs it does what the C original does |
| SD6 | the checked original ends in FAULT wherever the C original leaves its memory, and nothing outside the buffer has changed | **HOLDS** | 441 of 441; on the other 562 it does what the C original does |
| SD9 | where the fixed C returns NULL, both fixed programs do | **HOLDS** | 180 of 180 |
| SD10 | a run that ends DONE returns two words, and the second is 0 | **HOLDS** | 3,571 of 3,571 |
| SD11 | the C compiled by clang and the Python copy agree | **HOLDS** | 1,003 of 1,003, for both functions |

**The checks stop the damage, not the bug.** Of the first 603 inputs 210 have the bug. On 173 the C leaves its memory, and the checked original stops. On the other 37 it stays inside, and there the original, checked or not, leaves
another result in the buffer than the fixed one and reports success.

## What a non-author read found, at 2db7d63e
The reader ran all of it again, and the C itself, and the numbers held. The first version of this page said that the fixed program is proved right at the machine, where the theorem gives only the pointer. It did
not say that nothing proves that the loops finish, nor that the loop header is not sudo's. The test never looked at the second returned word, and no input made the fix return NULL. Addendum 1 of the predictions is the answer.

## The controls
| id | the change | what happened |
|---|---|---|
| SDX1 | the fixed program in the original's place | it does what the original C function does on 0 of the 422 |
| SDX2 | the Python copy of the fixed function without its new test | the fixed program agrees with it on 664 of 1,003 |
| SDX3 | no look at the cells behind the buffer | the original ends DONE on 422 of 422: nothing but those cells shows the fault |
| SDX4 | one constant of the fixed program changed, the reader's | the second word is not 0 in 803 of 1,003 runs |
| SDX5 | the Python copy of the fixed function without its tests of the room | the fixed program agrees with it on 823 of 1,003 |

## Limits
- **This is not sudo, and the loop header is not sudo's.** The arguments are packed in one buffer and the outer loop counts them (`object-SUDO/extract_d6.py`). On inputs without the bug that changes nothing. With the bug it does: the
  reader ran the loop with sudo's own header on the first 603 inputs, and it leaves other memory on 129 of the 210 with the bug. Both overflow on 163, on 143 of them together. On V2 sudo's header writes one zero
  behind the buffer, and not four cells. Nothing here runs a command or gains a right.
- Where the bug fires, no theorem says what the unchecked original does. That it does what the C does is a test. *(Since 2026-12-21 one does on 47 of the 371 inputs with the bug, those on which the loop stays inside of its memory: `RESULTS-SUDO-P1-EXACT-UP.md`. On the other 324 this stands; of two calls of that kind, neither of them one of these inputs, a theorem says since 2026-12-22 what is written behind the buffer: `RESULTS-SUDO-HARM.md`.)*
- `size` and `k` are constants in each program; a cell of 64 bits holds one byte; the runs are under Rosetta 2 and not on an x86-64 processor (see RESULTS-S4-CRC32.md).
- The theorems' premises are not proved at the addresses of the runner. The reader compared the start state with them by reading. *(Later on
  2026-12-19, row 990: a script checks the start state against `DriverCall` on all 1,003 inputs, and no theorem applies to the 29 inputs with size 0,
  29 of SD9's 180, because no store has a region of 0 cells. The premises on the code and the layout are still not proved there.
  `RESULTS-S4-SUDO-START.md`.)* *(Corrected later the same day, after that row's non-author read, its F2 and F3: the layout premise `Ly.Ok` IS
  proved there (`layU_ok`); only the code premises are open. "No store has a region of 0 cells" needs `Placed` beside `Store.WF`, and is proved
  for every store and layout, `sudo_size0`.)* *(12-22: for the original loop the premises on the code are
  proved there too, `p1_ran`: `../RESULTS-S4-SUDO-RAN.md`. For the two fixed programs they are open.)* *(Later on 12-22: proved for these two as well, `p2_ran` and `p2j_ran`: `../RESULTS-S4-SUDO-RAN-FIXED.md`.)*
- The refutations on V1 and V2 are for the term with constant addresses, not for the one that was compiled.
- The corrections, addendum 1 and run s4u-002 are later than the non-author read.

**Run it again:** `XED=… SALTBUILD=… brownfield/s4/s4-sudo.sh NAME WORK`, about two minutes. The run of record is `logs/s4u-002.log`; s4u-001 is the first one, with 603 inputs and three programs.
