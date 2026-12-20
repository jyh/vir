# RESULTS — zlib's crc32_z as bytes, run (STATUS-vir row 986)

The predictions are `PREDICTIONS-S4-CRC32.md`, pinned at f3502943 before any byte of the program existed. This page scores them. Nothing proved is edited.

**In one line:** the program that `crc32_x86` is about, made from zlib's own C by clang, the translator T and the proved compiler, is now 70,541 bytes of machine code, and in 693 of
693 runs it returns the CRC-32 that the system's zlib returns.

## The chain, and what each link rests on
| link | rests on |
|---|---|
| zlib's `crc32_z` (crc32.c at a28e8d5a, the configuration without the word-at-a-time path, the table as a parameter) to LLVM IR | clang, at -O0: trusted |
| LLVM IR to the term | T, a translator: not proved, tested elsewhere in this layer |
| the term returns the CRC-32, defined bit by bit, if it finishes | **proved** (`GreenCrc32CvV.lean`) |
| the compiled program returns it too, in the x86 model, if it finishes, or stops out of room | **proved** (`crc32_x86`, S2B/X86Cv.lean:40) |
| the program to bytes | decoded by Intel XED: 16,302 of 16,302 instructions are the ones that Lean prints |
| the bytes on a processor | **tested here**, 693 runs, under Rosetta 2 |

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| CB1 | XED decodes the image to Lean's instructions, every one equal | **HOLDS** | 16,302 of 16,302 |
| CB2 | for every pair (crc, len) of the test the program differs from the first one in the same two places | **HOLDS** | 324 programs, each compared by Lean, instruction by instruction |
| CB3 | every run ends DONE with zlib's value | **HOLDS** | 693 of 693, 1,512,461 bytes: lengths 0 to 40 with three starting values and four kinds of bytes, 200 random lengths up to 5,000, one million |
| CB4 | from 16 bytes of input on, the room used is the same at every length | **HOLDS** | 1,104 bytes of ENV and 40 of STACK, from length 8 to 1,000,000 |
| CB5 | the buffer and the table are unchanged | **HOLDS** | 693 of 693 |
| CB6 | a million bytes in less than 5 seconds, and at least 50 times as long as zlib | **HOLDS** | 0.11 seconds, 4,645 times as long as the system's zlib, which takes 24 microseconds and so cannot be this byte-at-a-time loop. One measurement; the same C compiled by clang was not timed |

## The controls
| id | the change | what happened |
|---|---|---|
| CBX1 | one byte of the image, the condition of a jump | the comparison names the instruction: number 26, `JB` in Lean and `JNB` in the bytes; the other 16,301 agree |
| CBX2 | the same image, run | wrong on 99 of 99 runs |
| CBX3 | one entry of the table in memory is wrong | wrong on 53 of 99 |
| CBX4 | the code has len + 1 | wrong on 92 of 99 |

The 99 are every seventh of the 693. One control showed a fault in a tool before it was needed: `decode.c` did not print the count register of a shift, so `shr rdx, cl` and `shr rdx, 1` looked the same.
It prints it now. Master's `s4/` has no shift, so nothing there is affected.

## What a non-author read found, at 2db7d63e
The figures held. The page said "693 buffers" where there are 693 runs: 362 different buffers, 684 different pairs of a starting value and a buffer. It did not say that nothing proves that the loop finishes. And `s4-crc.sh` did
not stop when CB1 was red. It does now: with the reader's wrong byte in the image it ends with exit 1, at the comparison of the images, and at CB1 when that one is taken out. Run s4c-002 is the corrected script's.

## Limits
- **Nothing here proves that the loop finishes.** The theorem is about source runs that do. *(Later on 2026-12-19: it is proved. `crc32_x86_reaches`, S2B/X86CvReaches.lean, has no such premise and no exit out of room; `RESULTS-TOTAL-OF.md`.)*
- **It is not a library function.** `crc` and `len` are constants in the program, so each call is its own program: the runner writes the two values into the code before it calls. Lean printed the
  program for each of the 324 pairs, and they differ nowhere else. That they differ nowhere else for EVERY pair is not proved.
- **One cell holds one byte.** The buffer takes 8 bytes of memory for each byte of data, as the theorem has it. A C caller's buffer would have to be copied first.
- **The theorem's premises are not proved at the addresses that the runner uses.** Master's `s4/` has that step for DEFLATE and the router (`DeflateAt.lean`, `RouterAt.lean`); this row has not.
  *(Later on 2026-12-19, row 990: the start state is checked against `DriverCall` on all 693 jobs by a script, and the layout premise `Lay3.Ok` is
  proved at these addresses, `CrcStart.lean`'s `layC_ok`; the code premises are still not proved here. `RESULTS-S4-CRC-START.md`.)*
- **The theorem allows an exit out of room.** The runs never took it with 1 MiB for each stack, and from 8 bytes of input on the room used did not grow, but nothing excludes it.
- **Not run on an x86-64 processor.** Rosetta 2 translates the code. This branch is not public, so GitHub's runners cannot have it.
- zlib is the judge of the value, and it is also where the C came from. The catalogue value for "123456789" is checked in `CrcSpec.lean`, apart from zlib.
- The corrections are later than the non-author read.

**Run it again:** `XED=… SALTBUILD=… brownfield/s4/s4-crc.sh NAME WORK`, about 90 seconds. The log of the run of record is `logs/s4c-001.log`.
