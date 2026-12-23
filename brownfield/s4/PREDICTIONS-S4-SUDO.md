# PREDICTIONS — sudo's CVE-2021-3156, the original and the fix, as bytes, run (STATUS-vir row 987)

Pinned 2026-12-19, off 24f37d88, before either program is printed.

**Why.** Row 986 ran a function that was right. This row runs one that was wrong. `unescape_packed.c` is the loop of sudo 1.9.5p1 that copies a command's arguments into a buffer, with the bug of
CVE-2021-3156: an argument that ends in a single backslash makes it step over the argument's end and go on copying what lies behind. `unescape_packed_fixed.c` is the same loop of 1.9.5p2. The bug
has been public and fixed since January 2021. The layer proves the fixed one right (`unesc_x86`, S2B/X86Uv.lean:51), proves the original right where no argument has the bug (`unesc_p1_x86_value`,
X86Up.lean:51), and refutes it elsewhere (`p1_refuted_V1`, `p1_refuted_V2`). Nobody has run any of the programs.

## The three programs
1. **fixed**: the program of `unesc_x86`, compiled without bounds checks, as its proof allows.
2. **original**: the program of `unesc_p1_x86_value`, compiled without bounds checks. Where the bug fires no theorem speaks of it.
3. **original, checked**: the same term through the same compiler with its bounds checks on (`lower3`).

## The test
`size` is what sudo's caller computes: the sum of the arguments' lengths, each with one byte more. `user_args` has exactly `size` cells, and cells with a known pattern lie behind it. The memory of the arguments
goes on behind the last one, as it does in a real process: more bytes, then a zero. The expected memory comes from a Python copy of each C function that records every read and write. The inputs: the packet's V1, V2
and V3, and 600 random ones, 1 to 4 arguments of up to 8 characters from `a`, `b`, blank and backslash, with 0 to 12 bytes behind them.

## Known when this was pinned
The two C files, the theorems' statements, and what row 986 found for another program. Neither program was printed. No run was made.

## Predictions
- **SD1.** XED decodes each of the three images to the instructions that Lean prints, every one equal.
- **SD2.** For each program, two pairs (size, k) give programs that differ only in constants that `mov rax, imm` loads, at the same places for every pair of the test.
- **SD3.** The fixed program ends DONE on every input, with the memory of the fixed C function, and no cell outside `user_args` changes.
- **SD4.** On every input without the bug the original gives the same memory as the fixed one.
- **SD5.** On every input where the original C function writes behind the buffer, the compiled original does it too: it changes the cells behind `user_args`, the same ones to the same values as the C
  function. V2 is one of these.
- **SD6.** The checked original ends in FAULT on every input where the original C function reads or writes outside its memory, and then no cell outside `user_args` has changed.

## Controls
| id | the change | what must happen |
|---|---|---|
| SDX1 | the fixed program's image is run as if it were the original | SD5's comparison fails |
| SDX2 | the Python copy of the fixed function without its test for the end of the argument | SD3's comparison fails |
| SDX3 | the pattern behind `user_args` is not looked at | the original passes on at least one input where it overflows: so it is the pattern that shows the fault |

**Not claimed.** That this is sudo. It is one loop, with the arguments packed in one buffer. The programs run under Rosetta 2 and not on an x86-64 processor.

## Addendum 1: after a non-author read
Pinned 2026-12-19, off 2db7d63e, before the program named below is printed and before any input named below is run by a compiled program of this row.

**Why.** A reader found that the numbers hold and that the words and the test fall short. At the machine, `unesc_x86` gives the returned pointer and not the bytes in the buffer. The second returned word was never
looked at. No input made the fix return NULL. The only white space in the inputs was the blank, and no byte was above 127. The expected memory came from a Python copy alone. (The reader ran 400 inputs of its own
with a smaller size on the fixed program, and 600 with other bytes, and all agreed with the C.)

**A fourth program, `fixedj`:** the fixed loop, hardened, the program of `unesc_x86j_out` (S2B/X86OutUj.lean:15). That theorem gives every cell of `user_args` in the x86 model. It has not been printed or run.

**More inputs,** beside the 603: 200 with a size below the one that sudo's caller computes, and 200 whose characters come from all of 1 to 255, with white space and backslashes often.

**Native C:** both C files are compiled by clang and run on every input, with marked bytes around the buffer.

- **SD7.** The decoded image of `fixedj` is the program that Lean prints, and two of its programs differ in two fields only.
- **SD8.** `fixedj` does what the fixed C function does, on all 1,003 inputs, and changes nothing outside `user_args`. So does `fixed`.
- **SD9.** On at least 100 of the 200 inputs with the smaller size the fixed C returns NULL, and both fixed programs do so too.
- **SD10.** Every run that ends DONE returns two words, and the second is 0.
- **SD11.** The native C and the Python copy agree on all 1,003 inputs, for both functions.
- SD4, SD5 and SD6 hold on the larger set too, with "no bug" read as "no bug, and the caller's size".

| id | the change | what must happen |
|---|---|---|
| SDX4 | the constant of the fixed program that the reader changed (its second returned word becomes 1) | SD10's comparison fails |
| SDX5 | the Python copy of the fixed function without its two tests of the room | SD8's comparison fails |
