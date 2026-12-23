# PREDICTIONS-FIELD-READS-ALL: the pass of row 994 on the other programs (STATUS-vir row 995)

Written 2026-12-19, before any size after the pass was evaluated but `crc32_z`'s, and before any Lean of this row was given to the compiler.

## What is known at this point
- The pass, `FR.optC` (`Brownfield/FieldReads.lean`), is proved for any compiled program: `s3_refines_opt`. It was used on one, `crc32_z` in its plain translation: 16,302 instructions before, 3,210 after.
- Three more sizes before the pass are on record: hardened `adler32_z`, 65,651 instructions in its table body; c-ares's whole function, 1,534,504 in its table body; DEFLATE, 14,173, and the router, 731,
  both on the master branch.
- Row 991 gave each of the 28 programs a theorem that says "it reaches its answer", 42 theorems in all, and two numbers for the room that it needs (`tools/rooms.tsv`). A is the number of words of the
  dispatcher's argument: 5 or 6 for five programs, 10 to 30 for the other 23.

## The plan
1. The sizes, before and after, for the 28 programs, DEFLATE and the router.
2. One generic theorem: the composition that every x86 theorem of the layer applies (`G`, S2B/X86Gen.lean, and its form with the memory, `G_mem`), for the program after the pass. And one generic lemma: the pass
   keeps the two numbers of the room, so that no program's room is evaluated again.
3. A script writes the 41 other theorems: each is row 991's `…_reaches` with the new program in place of the old one, and its proof is the old x86 proof with the new composition in place of `G`.
4. A check in Lean, not on text: in each new statement, take the pass out again (`optT t` ↦ `t`, `optC c` ↦ `c`), and it is the old statement.
5. One program more as bytes: sudo's fixed loop, on the 1,003 inputs of row 987.

## Predictions: the sizes
A read of field i of an argument of A words costs about the sum of all that lies behind each link, so about A² in the mean; after the pass it costs two instructions for each word read. So the factor grows with A.

| id | prediction |
|---|---|
| FA1 | The counting function gives 16,302 and 3,210 for `crc32_z`, and the two table bodies above: 65,651 and 1,534,504. |
| FA2 | All 28 get smaller. |
| FA3 | The 23 programs with A of 10 or more shrink to less than a third. |
| FA4 | The five with A of 5 or 6 shrink by a factor between 1.3 and 3. |
| FA5 | c-ares's whole function, A = 30, has at most 100,000 instructions after the pass: 15 times smaller at least. It has the largest factor of the 28. |
| FA6 | DEFLATE shrinks by less than a third: its step takes one pointer and its length, and the state is in memory. The router shrinks by less than a tenth. So neither gets a theorem in this row. |

## Predictions: the theorems
| id | prediction |
|---|---|
| FA7 | The generic file (the composition after the pass and the lemma on the room) names no program and has less than 200 lines. |
| FA8 | The lemma on the room holds with the SAME three numbers A, E and F, as an implication: if the old program is `roomy A E F`, so is the new one. |
| FA9 | 41 theorems by the script, 42 with `crc32_z`'s, and the three standard axioms at most. At most three repairs of the script after its files first go to Lean. |
| FA10 | All 27 files build in under three minutes together, when what they import is built. |
| FA11 | The check of point 4 accepts 41 of 41. |

## Predictions: the machine
| id | prediction |
|---|---|
| FA12 | sudo's fixed loop after the pass leaves the same record as before it on 1,003 of 1,003 inputs, and is at least twice as fast, under Rosetta 2. |

## The controls, named before they are run
| id | the change | must fail in |
|---|---|---|
| FX1 | `drop n` of a slice keeps the old length | the lemma that the pass keeps an operand's width, on which the lemma on the room stands |
| FX2 | a new statement with one of its numbers changed (the room E of one program, less one) | the check of point 4, at that theorem and no other |
| FX3 | the pass left out of one premise of one statement | the proof of that theorem; the check of point 4 does not see it, and the page says so |
| FX4 | "a run of the new program is a run of the old one", the converse of `opt_run` | it is false: a program of one operand that is stuck before the pass and answers after it |

## What would show it wrong
- A proof of an x86 theorem that uses the old program's code beyond `G`: then the script cannot carry it, and the theorem is named here as not done.
- A program whose room grows under the pass.

## Not claimed
No number of steps for these 27: that needs a checker for more loops (row 996). No new claim about memory: 12 of the 42 speak of it, as before.
