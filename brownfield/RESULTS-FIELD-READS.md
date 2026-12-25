# RESULTS: the same program without the copies of its field reads (STATUS-vir row 994)

The predictions are `PREDICTIONS-FIELD-READS.md`, pinned at d9108527 before any Lean of this row was given to the compiler. This page scores them. No proof that existed before is edited, and the
compiler is not changed.

**In one line:** a small pass on a compiled program takes out the copies that its field reads make. It is proved for every word program, for each run that does not overflow; the machine code answers where the old program's run ends with an answer and there is room. zlib's `crc32_z` after it has 3,210 instructions instead of
16,302, is proved to return the same CRC-32 within **3,458 + 296 · len** steps of the x86 model instead of 22,247 + 939 · len, and takes a third of the time on a million bytes (one machine, Rosetta 2). The premises are the old theorem's: zlib's table in memory, the compiler's start state and layout, and its 2,064 and 56 bytes of room.

| crc32_z | before | after |
|---|---|---|
| instructions in the program | 16,302 | 3,210 |
| bytes of machine code | 70,541 | 14,127 |
| proved steps, at most | 22,247 + 939 · len | 3,458 + 296 · len |
| counted, a million bytes | 930,256,773 | 286,751,137 |
| the million bytes under Rosetta 2, the middle of 5 | 113 ms | 36 ms |
| the compiler's own stacks: what the theorem asks for, in bytes | 2,064 and 56 | 2,064 and 56 |

## The pass
The compiler reads a variable of the C function out of the dispatcher's argument by a chain `fst (snd (snd …))`. Each link is an operand of its own, and the code of an operand copies all of what it is made
from before it takes a part. `optC` (`Brownfield/FieldReads.lean`) replaces `take n` and `drop n` of a slice of the environment by the smaller slice, from the inside out. So a chain becomes one slice, and only its words
are copied.

## What is proved
| theorem | what it says |
|---|---|
| `optO_eval` | generic: where the old operand has a value or overflows, the new one does the same |
| `opt_run` | generic: a run of the old program that does not end in an overflow is a run of the new one, with the same environments and memory, and as many word steps |
| `s3_refines_opt` | generic: if the old program's run ends with an answer, the machine code of the new program reaches the same answer, within the price of its run and 3 steps, or some state of the new program has no room left; `crc32_x86_fast` excludes that by its two numbers |
| `crc32_x86_fast` (S2B/X86CvFast.lean) | crc32_z: the statement of `crc32_x86_steps`, with the new program in it and the new number. A script writes the file from the old one: `tools/mk_x86cvfast.py` |
| `crc32_x86_fastCr` (S2B/X86WitCrFast.lean) | a closed call that meets all its premises: two bytes, within 4,050 steps |

It is an implication and not an equality: the old program must have a run that ends. For crc32_z it has one for every buffer (row 991). The proof needs no new simulation: the word machine is deterministic, so every state of
the new program is the image of a state of the old run, and what the lowering needs at that state holds because it held for the old one.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| PO1 | the pass and the theorem on runs, no program named, in less than 250 lines | **HOLDS** | the theorem that it names, `opt_run`, ends at line 240. This row said FALSE: it had counted the two theorems after it, to line 280. The file has 346 |
| PO2 | `crc32_x86_fast`, the premises of `crc32_x86_steps`, the three standard axioms | **HOLDS** | run bf-1098, `saltbuild EXIT=0` |
| PO3 | the checker of row 992 accepts the same ten labels, unchanged | **HOLDS** | `f_labels` |
| PO4 | less than half of the 16,302 instructions | **HOLDS** | 3,210, a fifth |
| PO5 | between 285 and 310 steps for a byte, and at most 4,500 besides | **HOLDS** | 296 and 3,458 |
| PO6 | zlib's value on 693 of 693 runs, and no run above its number | **HOLDS** | 435,271,307 instructions counted; from 1,000 bytes on a run takes 96.2 % to 96.9 % of its number |
| PO7 | at least twice as fast on a million bytes | **HOLDS** | 3.1 times. One machine, under Rosetta 2, five runs of each in turn |

PO6: the interpreter that counts leaves the processor's record on 693 of 693, the bytes are decoded by Intel XED to Lean's instructions, 3,210 of 3,210, and no run changed the buffer or the table. Run `s4/logs/s4cf-001.log`.

## The controls
| id | the change | predicted | what happened |
|---|---|---|---|
| PX1 | `drop n` of a slice keeps the old length | the lemma on operands | `mkDrop_eval`, and nothing else (bf-1099) |
| PX2 | `take n` of a slice always has length n | the same | `mkTake_eval`, and nothing else |
| PX3 | 295 steps for a byte | the checker refuses | it does: `f_px3`, checked by the kernel |

The same file has the unchanged text too, and it has no error.

## Limits
- **The pass is behind the compiler, not in it.** The compiler's theorems are about the old program. `s3_refines_opt` joins the two.
- Used here on crc32_z's plain translation only. Nothing in the pass is special to it. *(Later on 2026-12-19: on all 28 programs, `RESULTS-FIELD-READS-ALL.md`.)*
- The new program does the same word steps as the old one. What is left of the 296: an access of memory or an operation copies its operands in and its answer out, and each trip passes the twelve words of the
  dispatcher's argument. The same C through clang -O2 was not measured.
- As before: clang at -O0 and the translator T are trusted; one byte takes one cell of 8 bytes; `crc` and `len` are constants in the program; the theorem says nothing of the memory; a step is an instruction of the
  model, not a time. The machine runs were on a Mac, not on an x86-64 processor.
- The room is three numbers: the two above, and the compiler's operand buffer, 13 words for the new program.
- The first build, bf-1095, failed. PX1 and PX2 ran on a file that `tools/mk_px_reds.py` writes.

## What a non-author read found
One reader, of this row and of row 995, at 016278cc: no theorem, size, time or control is wrong. Corrected here: the two sentences on "every program" without their premises; the alternative that `s3_refines_opt` keeps;
PO1, which holds; where the scripts are. The corrections are later than the read.

**Build it again:** `./logged-build.sh NAME Brownfield.S2B.X86WitCrFast`, seconds when what it imports is built; `XED=… SALTBUILD=… brownfield/s4/s4-crc-fast.sh NAME WORK`, under a minute.
