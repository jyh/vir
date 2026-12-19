# RESULTS: the copies of field reads out of every program of the layer (STATUS-vir row 995)

The predictions are `PREDICTIONS-FIELD-READS-ALL.md`, pinned at 6471bdfd before any size after the pass was evaluated but `crc32_z`'s, and before any Lean of this row was built. No file of an earlier
row is edited, but for one line in `RESULTS-FIELD-READS.md` that points here.

**In one line:** the pass of row 994 was used on one program; here it is used on all 28. They go from 2,883,568 instructions together to 153,132, the largest from 1,534,718 to 23,890. Each of the 42 theorems that
say "the compiled program reaches its answer" holds for the new program, under the old theorem's premises with the new program in them: the C function's domain, the layout, the start state, and the same room.

## The sizes
A is the number of words of the dispatcher's argument: what one jump between two blocks passes on. A variable read out of it cost a copy of all that lay behind it, at every link of the chain.

| program | A | before | after | factor |
|---|---|---|---|---|
| c-ares `ares_create_query`, whole, hardened | 30 | 1,534,718 | 23,890 | 64.2 |
| musl `__dn_expand` 1.1.2, hardened | 20 | 266,496 | 9,450 | 28.2 |
| musl `__dn_expand`, an agent's fix, hardened | 17 | 144,395 | 7,941 | 18.2 |
| sudo's loop with the size loop before it, hardened | 18 | 157,726 | 10,082 | 15.6 |
| sudo's loop, the fix of 1.9.5p2 | 14 | 58,477 | 4,737 | 12.3 |
| sudo's loop, the fix of 1.9.5p2, hardened | 14 | 60,757 | 5,545 | 11.0 |
| c-ares's name writer, 1.12.0 | 13 | 71,581 | 6,801 | 10.5 |
| c-ares's name writer, 1.11.0 | 13 | 71,596 | 6,816 | 10.5 |
| c-ares's name writer, 1.12.0, hardened | 13 | 75,039 | 8,215 | 9.1 |
| c-ares's name writer, 1.11.0, hardened | 13 | 75,054 | 8,230 | 9.1 |
| `strlcpy` | 12 | 30,102 | 3,448 | 8.7 |
| sudo's loop, 1.9.5p1 | 12 | 28,886 | 3,506 | 8.2 |
| `strlcpy`, hardened | 12 | 31,058 | 3,852 | 8.1 |
| zlib `adler32_z` | 12 | 57,108 | 7,290 | 7.8 |
| sudo's loop, 1.9.5p1, hardened | 12 | 30,559 | 4,213 | 7.3 |
| sudo's loop, an agent's fix, hardened | 12 | 32,913 | 4,557 | 7.2 |
| zlib `adler32_z`, hardened | 12 | 65,753 | 10,825 | 6.1 |
| zlib `crc32_z` | 12 | 16,302 | 3,210 | 5.1 |
| sudo's loop, a mutant | 10 | 15,445 | 3,187 | 4.8 |
| a toy sum and copy | 10 | 4,595 | 987 | 4.7 |
| zlib `crc32_z`, hardened | 12 | 18,399 | 4,119 | 4.5 |
| sudo's loop, a mutant, hardened | 10 | 16,989 | 3,995 | 4.3 |
| a toy sum and copy, hardened | 10 | 7,215 | 1,957 | 3.7 |
| c-ares's count | 6 | 3,460 | 1,580 | 2.2 |
| c-ares's count, an agent's fix, hardened | 6 | 3,553 | 1,775 | 2.0 |
| c-ares's count, hardened | 6 | 4,125 | 2,085 | 2.0 |
| c-ares's size | 5 | 573 | 369 | 1.6 |
| c-ares's size, hardened | 5 | 694 | 470 | 1.5 |
| all 28 | | 2,883,568 | 153,132 | 18.8 |

Counted by Lean's own functions (runs bf-1106 and bf-1107), each program with its arguments 0; no count depends on them. The order follows A, nearly: that is the quadratic cost of the chains.

**DEFLATE and the router**, on the master branch, hardly change: 14,173 instructions to 14,085, and 731 to 731 (`logs/dsizes-995.log`; counted with the index checks that those two programs have, where the 28 have none). Each takes one pointer with its length and keeps its state in memory, so it has no long chain to read. They get no theorem here.

## What is proved
| theorem | what it says |
|---|---|
| `roomy_opt` (Brownfield/FieldReadsAll.lean) | generic: the Boolean on the room has the same value before and after the pass, for the same three numbers. So no program's room is evaluated again |
| `needW_optC` | generic: the new program never asks for more words of the buffer than the old one |
| `compile_x86_mem_opt`, `compile_x86_noovf_opt` | generic: the composition that the x86 theorems of the layer apply, for the program after the pass, given the room. Their conclusion keeps that composition's second alternative, "or it stops out of room", which the premise excludes; the 42 theorems do not have it |
| 41 theorems `…_fast`, in 27 files `S2B/Fast*.lean` | for each `…_reaches` of row 991: the same statement with the new program in place of the old one |
| `dnM2_x86j_out_fast_answers` | musl's fix, with no premise on its reference function, as in row 991 |

With `crc32_x86_fast` of row 994 that is 42 of 42. `tools/mk_fast.py` writes the files. A proof is the old x86 theorem's own proof, for five of them that of a theorem with the same statement in X86Gen, X86GenCS or X86GenCSj, with the new composition in place of the old one, so nothing about a C function is proved again.

**What "answer" covers** is row 991's: 12 of the 42, the ones named `…_out_fast`, give the returned value and the cells afterwards: for musl's two and sudo's loop with the size loop, every buffer that the theorem speaks of; for the other nine, the buffers that the function writes, and not its input. None speaks of a cell outside. The other 30 give the returned value alone.

**The statements are compared as terms** (`S2B/FastCheckA.lean`, `FastCheckB.lean`): put the pass around the program in the old statement, everywhere but in the relation on values, and it is the new statement;
take it out of the new one, and it is the old. 42 of 42, both ways: the 41 and the corollary. `crc32_x86_fast` is not among them, its statement names the program by two definitions; the reader compared it as a term, and it is right. The check would not see a program hidden behind a definition, nor a proof by `sorry`; neither is the case in any of the 42, whose axioms are printed. The relation on values still names the old table: it reads a table only for function values, and none of these functions returns one.

## As bytes
sudo's fixed loop, plain and hardened, after the pass: the bytes are decoded by Intel XED to Lean's instructions, 4,737 of 4,737 and 5,545 of 5,545. On the 1,003 inputs of row 987 each leaves the record of the program before
the pass: the verdict, the answer's words, the room used, and every cell that changed. Run `s4/logs/s4sf-001.log`.

| one call on 425 bytes, the middle of 5, Rosetta 2 | before | after | |
|---|---|---|---|
| the fixed loop | 444.7 µs | 38.6 µs | 11.5 times |
| the fixed loop, hardened | 453.5 µs | 43.9 µs | 10.3 times |

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| FA1 | the counting function gives the four sizes on record | **HOLDS** | 16,302 and 3,210; table bodies 65,651 and 1,534,504 |
| FA2 | all 28 get smaller | **HOLDS** | 28 of 28 |
| FA3 | the 23 with A of 10 or more, to less than a third | **HOLDS** | the least factor is 3.7 |
| FA4 | the five with A of 5 or 6, by a factor of 1.3 to 3 | **HOLDS** | 1.5 to 2.2 |
| FA5 | c-ares whole, at most 100,000, the largest factor | **HOLDS** | 23,890; 64 times. The prediction was far too careful |
| FA6 | DEFLATE by less than a third, the router by less than a tenth | **HOLDS** | 0.6 % and nothing |
| FA7 | the generic file, less than 200 lines, no program named | **HOLDS** | 178 |
| FA8 | the room with the same three numbers, as an implication | **HOLDS** | more: an equality |
| FA9 | 41 theorems by the script, standard axioms, at most three repairs | **HOLDS** | no repair. The generic file took one: a wrong name in a lemma of six lines (bf-1108) |
| FA10 | all files in under three minutes | **HOLDS** | 23 seconds for the 27 files and the two checks, run bf-1110 |
| FA11 | the check accepts 41 of 41 | **HOLDS** | 42 of 42, the corollary too |
| FA12 | sudo's fixed loop: the same record on 1,003 of 1,003, at least twice as fast | **HOLDS** | both forms; 11.5 and 10.3 times |

## The controls
| id | the change | predicted | what happened (bf-1111, five errors) |
|---|---|---|---|
| FX1 | `drop n` of a slice keeps the old length | the lemma on widths | `wid_mkDrop`, and nothing else in its section |
| FX2 | one word of room less in strlcpy's new statement | the check on statements | refused in both directions. The 42 true ones pass beside it |
| FX3 | the pass left out of one premise, `hNt`. The statement is still true, the new program needs no more than the old; it is the proof by script that does not carry it | the proof; "the check does not see it" | the proof fails at that premise, with a recursion limit and not a mismatch. Taking the pass out does not see it, as predicted; putting it in, the direction added after the pin, does |
| FX4 | the converse: a run of the new program is a run of the old one | false | `opt_strict` (FieldReadsControl.lean): a program that is stuck before the pass and answers after it. It is a word program written for this, not the compiler's output |

The unchanged text of FX1 and of FX3 stands in the same file and has no error. `tools/mk_fast_reds.py` writes the file.

## Limits
- **No number of steps** for the 41: the programs return, not how soon. The times above are two loops on one machine.
- **The pass is behind the compiler, not in it.** The compiler's theorems are about the old program.
- The premises of all 42 are met at a closed call: `RESULTS-CLOSED-CALLS.md` (row 993), later on the same day, and `crc32_x86_fastCr`.
- As before: clang at -O0 and the translator T are trusted; one byte takes one cell of 8 bytes; a scalar parameter of the C function is a constant in the program; the machine is the Lean model of x86-64. The byte runs were on a Mac, under Rosetta 2, not on an x86-64 processor.

## What a non-author read found
One reader, at 016278cc: no theorem, size, time or control is wrong; all 28 sizes after the pass and 24 of the 28 before it were counted again from the code list of the program that the theorems name, and every result type was shown to make the
relation on values independent of the table. Corrected here: what "answer" covers; what the generic compositions still say; which 42; the log of DEFLATE's and the router's sizes; what the check does not see; FX3 and FX4. The corrections are later than the read.
Not checked by the reader: the byte runs, the translator T, the proofs of the `_reaches` theorems.

**Build it again:** `python3 -I tools/mk_fast.py --check`, then `./logged-build.sh NAME Brownfield.S2B.FastCheckA Brownfield.S2B.FastCheckB Brownfield.FieldReadsControl`: half a minute when what they import is built.
`XED=… SALTBUILD=… brownfield/s4/s4-sudo-fast.sh NAME WORK`: under a minute.
