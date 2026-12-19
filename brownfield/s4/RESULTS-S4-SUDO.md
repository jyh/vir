# RESULTS — sudo's CVE-2021-3156, the original and the fix, as bytes, run (STATUS-vir row 987)

The predictions are `PREDICTIONS-S4-SUDO.md`, pinned at c592d6f4 before either program was printed. This page scores them. Nothing proved is edited.

**In one line:** the loop of sudo 1.9.5p1 that had the bug, taken from its C through our compiler to machine code, writes behind its buffer on 163 of 603 inputs and then reports success;
the loop of 1.9.5p2, which is proved right, never does; and the original compiled with the compiler's bounds checks stops instead.

## The bug, in two lines
The loop joins a command's arguments into one buffer, whose size the caller has computed. An argument that ends in a single backslash makes the loop step over the argument's end, so it goes on copying
what lies behind, and behind the buffer's end too. It has been public and fixed since January 2021.

## What was run
| program | from | a theorem says | instructions | checked |
|---|---|---|---|---|
| fixed | the C of 1.9.5p2 | right on every input of its domain (`unesc_x86`) | 58,477 | no |
| original | the C of 1.9.5p1 | right where no argument has the bug (`unesc_p1_x86_value`); refuted on V1 and V2 | 28,886 | no |
| original, checked | the same term | the compiler's: a bad access ends in FAULT (`compile_x86`) | 28,974 | yes |

On the packet's input V2, the arguments `\` and `x` with `AAAA` behind them, the buffer has 4 cells. The original writes `A A A` and a zero into the four cells after it. The fix writes nothing there. The checked
original stops.

## The predictions, scored
603 inputs: V1, V2, V3 and 600 random ones; 210 have the bug.

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| SD1 | each image decodes to the instructions that Lean prints | **HOLDS** | 58,477, 28,886 and 28,974, every one equal |
| SD2 | two calls' programs differ only in the constants size and k | **HOLDS** | 74 pairs for each of the three programs, compared by Lean |
| SD3 | the fixed program leaves the memory of the fixed C function, and nothing outside the buffer changes | **HOLDS** | 603 of 603 |
| SD4 | without the bug in the input, the original does what the fixed one does | **HOLDS** | 393 of 393 |
| SD5 | where the C original writes behind the buffer, the compiled one writes the same cells | **HOLDS** | 163 of 163, up to 12 cells behind; on all 603 inputs it does what the C original does |
| SD6 | the checked original ends in FAULT wherever the C original leaves its memory, and nothing outside the buffer has changed | **HOLDS** | 173 of 173; on the other 430 it does what the C original does |

Of the 210 inputs with the bug, 37 stay inside the memory: what lies behind the argument ends soon enough. On all 37 the original leaves another result in the buffer than the fixed one, and reports success.

## The controls
| id | the change | what happened |
|---|---|---|
| SDX1 | the fixed program in the original's place | it does what the original C function does on 0 of the 163 |
| SDX2 | the Python copy of the fixed function without its new test | the fixed program agrees with it on 393 of 603, the inputs without the bug |
| SDX3 | no look at the cells behind the buffer | the original ends DONE on 163 of 163: nothing but those cells shows the fault |

## Limits
- **This is not sudo.** It is one loop of it, with the arguments packed in one buffer, as `object-SUDO/` says. Nothing here runs a command or gains a right.
- What each C function does is a Python copy of it, written for this row. That the copy of the original is right is supported by the compiled original doing the same on 603 inputs, and by the theorem where it speaks.
- Where the bug fires, no theorem says what the unchecked original does. That it does what the C does is a test.
- `size` and `k` are constants in each program; a cell of 64 bits holds one byte; the runs are under Rosetta 2 and not on an x86-64 processor (see RESULTS-S4-CRC32.md).
- The theorems' premises are not proved at the addresses of the runner.
- No non-author read yet.

**Run it again:** `XED=… SALTBUILD=… brownfield/s4/s4-sudo.sh NAME WORK`, about 80 seconds. The log of the run of record is `logs/s4u-001.log`.
