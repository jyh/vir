# PREDICTIONS — zlib's crc32_z as bytes, run (STATUS-vir row 986)

Pinned 2026-12-19, off ee1b258f, before any byte of the program exists.

**Why.** `crc32_x86` (brownfield/Brownfield/S2B/X86Cv.lean:40) says that the x86 model, running the program that the proved compiler makes from T's term for zlib's
`crc32_z`, returns the CRC-32 of the buffer, or stops out of room. Nobody has run that program. This row turns it into machine code with the method of `s4/` on
master (assemble, decode with Intel XED, compare with Lean's own instructions), runs it, and compares it with the system's zlib.

Nothing proved is edited. New files go in `brownfield/s4/` only.

## What was known when this was pinned
From one Lean run that printed the program for two argument pairs:
- It has 16,302 instructions, for both pairs, and one function in its table.
- `crc` and `len` are constants in the program. The two programs differ in exactly two instructions, each `mov rax, imm64`.
- Every instruction form but one is a form that `s4/` has handled: the new one is `shr rdx, cl`.
- The table and the buffer are capabilities: four words in ENV. A cell of the buffer is a 64-bit word that holds one byte; a cell of the table holds one 32-bit entry.

## The design
- `EmitCrc.lean` prints the program for one pair. Every `mov rax, imm` is written with the 10-byte encoding, so the length of an instruction does not depend on the constant. Then
  the program for another pair has the same layout, and its machine code is the same but for two 8-byte fields.
- The same Lean run prints, for every (crc, len) that the test uses, the instructions that differ from the first program's. The test patches the fields that this list names, and no others.
- `run_crc.c` sets up the start state of the theorem (`S3.DriverCall`), calls the code once for each buffer in a child process, and reads the status, the returned word
  and the room used.
- The expected value is zlib's `crc32` from the system's library.

## Predictions
- **CB1.** XED decodes the image to the 16,302 instructions that Lean prints, every one equal.
- **CB2.** For every pair that the test uses, the program differs from the first one in exactly the same two places.
- **CB3.** Every run ends DONE, with one word, and that word is zlib's CRC-32. The runs: every length from 0 to 40 with three starting values and four kinds of bytes, 200 random lengths up to 5,000,
  and one buffer of 1,000,000 bytes.
- **CB4.** The room used does not grow with the length: from 16 bytes of input on, ENV and STACK use are the same at every length.
- **CB5.** The buffer and the table are unchanged after every run.
- **CB6.** One million bytes take less than 5 seconds under Rosetta 2, and at least 50 times as long as the system's zlib.

## Controls
| id | the change | what must happen |
|---|---|---|
| CBX1 | one byte of the image, the condition of a jump | the comparison with XED's decoding names the instruction |
| CBX2 | the same image, run | a wrong answer, or no answer, on at least one buffer |
| CBX3 | one entry of the table in memory is wrong | a wrong answer on at least one buffer |
| CBX4 | the `len` field is patched with len + 1 | the runs do not give zlib's value |

**Not claimed.** A library function: each call is its own program, with its arguments inside. A run on an x86-64 processor: this branch is not public, so GitHub's runners cannot have it, and the runs are
under Rosetta 2.
