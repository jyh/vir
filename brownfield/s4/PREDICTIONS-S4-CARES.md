# PREDICTIONS: the name writer of c-ares 1.11.0 (CVE-2016-5180) as bytes, run, plain and with bounds checks (row 1083)

Pinned 2026-12-22 by the 329th vir head, on local branch `brownfield-p1dom`, before either program was printed.

**Why.** Row 1082 says that this writer, as the compiler takes it, is safe if and only if the bytes that it writes fit its buffer. `PRICE-CHECKED-NEXT.md` notes that there is no run to hold that against: sudo's loop and CRC-32 were run as bytes in `s4/`, the c-ares writer never was. The bug is public and repaired since 2016. Nothing here goes beyond the function and its two buffers.

**The price.** One Lean run that prints the two programs (`EmitCares.lean`, a script file: no library build) and one run of the test, under a minute. What is taken over: the printer, the assembler, the decoder and the comparison as they are; the machine of `run_sudo.c` at the same addresses. What is simpler: the writer has no argument but its two pointers, so there is one program of each kind and no field to patch.

## The two programs
1. **plain**: the program of `cares_p1_x86_value_tight` (S2B/X86TightEv.lean), compiled without bounds checks.
2. **chk**: the same term through the same compiler with its bounds checks (`lower3`).

## The test
A case is a name and a room. The names are those of `tools/cares_native.py`: every one of up to 6 bytes over four byte values, and ten long ones at the limit of a label; 5,471. The rooms are 0 to |out| + 1, where `out` is what the C function writes for the name when it has room; 35,291 cases. Every cell that is not the name's holds a pattern before the call, the buffer's cells too. So each cell that is written shows, a 0 as well, and a read behind the name finds no NUL.

## Known when this was pinned
The C function, the specification `enc`, the theorems' statements, and the model's answer in every room (`tools/cares_fault_room.py`: a fault if and only if the room is below |out|, at the write to the first cell behind it; 191 names whose `out` is over the room that 1.11.0 computes). Neither program was printed and neither was run. Row 1082's Lean files were written and not yet built.

## Predictions
| id | prediction |
|---|---|
| CB1 | XED decodes both images to the instructions that Lean prints, every one equal. |
| CB2 | The C function, compiled by clang, and `enc` agree on every name, the bytes and the answer. |
| CB3 | plain ends DONE in every case, in a buffer that is too short as well: the answer of C as one word (-1 is 4294967295), `out` from the buffer's start, and no other cell changed. |
| CB4 | chk does the same where `out` fits. |
| CB5 | chk ends in FAULT where it does not. The room is then full with the first bytes of `out`, no cell behind it has changed, and none of the name's. (That the fault is the write to the first cell behind is not in any theorem.) |
| CB6 | plain writes behind the buffer in every case where `out` does not fit. |
| CB7 | In the room that 1.11.0 computes: 191 names are too long for it. On each of them plain writes behind the buffer and chk ends in FAULT. For `\.` the room is 2, plain writes a 0 at place 2, and chk stops with 1 and 46 in the buffer. |
| CB8 | No run changes more than 400 bytes of ENV (46 words and the 4 of the arguments) or 56 of STACK: the numbers of `cares_p1_x86_value_tight_reaches`. |

## Controls
| id | the change | what must happen |
|---|---|---|
| CBX1 | plain's runs are judged by CB5 | none passes |
| CBX2 | chk's runs are judged by CB5 with a room of one cell less | none passes |
| CBX3 | in plain's bytes a constant 63 is made 64, one place at a time | at one place at least, a name with a label of 64 bytes gets a wrong answer |

**Not claimed.** That this is c-ares: it is one function, cut out as `object-CARES/` says. The programs run under Rosetta 2 and not on an x86-64 processor. A cell is eight bytes wide, so "the first cell behind the buffer" is not the first byte behind a C array.
