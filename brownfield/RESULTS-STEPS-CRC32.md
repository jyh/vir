# RESULTS: how soon the compiled crc32_z returns (STATUS-vir row 992)

The predictions are `PREDICTIONS-STEPS-CRC32.md`, pinned at c5ffbf59 before any Lean of this row was written and before any cost was evaluated. This page scores them.
No proof that existed before is edited.

**In one line:** in the Lean model of x86-64, zlib's `crc32_z`, compiled by the proved compiler, is back with the CRC-32 of its buffer after at most **22,247 + 939 · len** instructions,
for every buffer and every length. It asks for what `crc32_x86_reaches` asks for: zlib's table in memory, the start state and the layout that the compiler fixes, and 2,064 and 56 bytes of room for the
compiler's own two stacks. On 693 runs of the machine code, up to a million bytes, no run takes more, and from 1,000 bytes on each takes at least 97.5 % of it.

## What is proved
| theorem | what it says |
|---|---|
| `crc32_x86_steps` (S2B/X86CvSteps.lean) | what `crc32_x86_reaches` says, and the number of steps is at most 22,247 + 939 · len. The premises are those of `crc32_x86_reaches`, the same text; none is added |
| `crc32_x86_stepsCr` (S2B/X86WitCrSteps.lean) | a closed call that meets all the premises: two bytes, within 24,125 steps |
| `opSimN_of` (StepsMop.lean) | generic: each fixed-width operation of the compiler takes at most one step for each instruction of its code |
| `cheap_main` (StepsCheck.lean) | generic: if the checker accepts a table of claims for a compiled dispatcher, no run of the WORD program costs more than the claims allow |
| `s3_refines_n` (StepsRun.lean) | generic: the machine matches a word run of cost t in at most t + 3 steps, or the program is out of room |

A step is one instruction of the model. They are counted from the first instruction of the program to its return, without the caller's call. `len` is the C argument as an unsigned 64-bit number.

## How
1. **An operation's steps, without a new proof of it.** The compiler's 22 kinds of fixed-width operation had a proved contract, "the answer is there after some number of steps", in 2,032 lines. That contract
   holds for every program that contains the operation's code. Take the program that is this code and nothing else: there a run that leaves the code stops. The code has no backward jump, so a run in it takes
   at most one step for each instruction. And it is the same run as in the whole program. So the number follows from the contract as it stands.
   The prices of the other seven kinds of step are in `k7/K7/TimeSim.lean`, 2,565 lines that a script made from the simulation lemmas for DEFLATE's running time; it is the same file here.
2. **The turns are counted on the compiled code.** Every loop is a call of one dispatcher, with a label that says which block comes next. The checker reads the compiled code once for each label. It keeps
   what it knows of each word: nothing, a constant, the length left plus a constant, or a test on the length. Each label has a claim, "from here at most a + b · x steps, with x bytes left", and the checker
   tests that each path fits. One theorem says that this is enough. The kernel evaluates the checker on crc32_z's code, with `crc` and `len` left as variables.

| from | to | steps on the way | bytes done |
|---|---|---|---|
| start | the loop of 8 | 82 + 592 + 995, and 3 for the entry stub | |
| the loop of 8, one trip | itself | 1,139 + 6,373 = 7,512, so 939 for a byte | 8 |
| the loop of 8, its end | the loop for the rest | 1,139 + 1,078 | |
| the loop for the rest, one trip | itself | 1,254 + 1,892 = 3,146 | 1, at most 7 times |
| its end | the return | 1,254 + 1,219 + 436 | |

So the price of a whole run is 6,798 + 7,512 · ⌊len / 8⌋ + 3,146 · (len mod 8), and the line 22,247 + 939 · len touches it where len mod 8 is 7.

## Measured
`s4/steps_crc.py` runs the committed machine code (`s4/image/crc32_z.P.bin`) twice on each of the 693 runs of row 986: on the processor, under Rosetta 2, and in an interpreter that counts. The two leave the same
record, verdict, answer and room, on 693 of 693. 1,417,008,585 instructions in all; the counts are in `s4/S4-CRC-STEPS.tsv`.

| length | instructions, at most | the bound |
|---|---|---|
| 0 | 6,773 | 22,247 |
| 7 | 28,697 | 28,820 |
| 8 | 14,215 | 29,759 |
| 40 | 43,983 | 59,807 |
| 1,000,000 | 930,256,773 | 939,022,247 |

For short buffers the bound is loose, unless len mod 8 is 7: it has room for 7 slow bytes whether they are there or not.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| NS1 | every operation's contract with its number, in less than 250 lines, with no lemma copied | **FALSE** in the length | 303 lines, `StepsMop.lean`. No lemma is copied for the contracts; the next row's two are for the step around them |
| NS2 | only `push_tail` and `sim_mop` need a copy | **HOLDS** | 142 lines, 15 of them changed |
| NS3 | the checker and its soundness, no program named, in less than 500 lines | **FALSE** in the length | 790 lines |
| NS4 | the kernel evaluates the checker in less than 60 seconds and 8 GB | **HOLDS** | the whole file in 1 second; 1.9 GB at most, measured beside the build (its log has no figure) and again by the reader |
| NS5 | no premise added; the three standard axioms | **HOLDS** | run bf-1092, `saltbuild EXIT=0`; the two statements differ in the name and in the bound |
| NS6 | 285 to 310 steps for a byte, and a constant of at most 4,000 | **FALSE**, both | 939 and 22,247. I had counted one copy of two steps for each field of the argument that is read; the code copies the fields behind it too, each time |
| NS7 | no run above its number; from 1,000 bytes on at least 94 % of it | **HOLDS** | 97.5 % to 99.1 %, on 166 runs |
| NS8 | at most 12 runs of Lean to the first green of the last theorem | **HOLDS** | 8, bf-1085 to bf-1092, two of them to print the prices |

## The controls
| id | the change | predicted | what happened |
|---|---|---|---|
| NX1 | 938 for a byte, and apart from it 3,145 in the last loop | the checker refuses | it does, both times: `nx1`, `nx1'` in StepsControl.lean, checked by the kernel |
| NX2 | a trip of 8 may start with 7 bytes left | the same | it does: `nx2` |
| NX3 | the last loop does not count down | the same | it does: `nx3`. The refusal is right: that program reads on to the end of the buffer, at 320,589 for a length of 3 in 100 cells, above the 25,064 of the claim |
| NX4 | the price of an operation is one step less: `StepsRun.lean` with both `mcost q + 7` made `mcost q + 6` | the counted copy of `sim_mop` | there, and nothing else (bf-1094) |
| | one byte of the machine code changed | not predicted | the interpreter's record is another one on 40 of 40 runs |

## One thing to take from it
**NS6 found the cost that a reading of the term did not show.** Most of the 939 steps are copies. The compiled block reads one variable of the C function by copying the rest of the argument
behind it, field after field. A compiler that went to the field directly would need about a third of the steps, by the same prices; that is my hand count in NS6, 295 for a byte. *(Later the same day: tried and proved, `RESULTS-FIELD-READS.md`, 296.)*

## Limits
- **A step is an instruction of the Lean model, not a time.** It says nothing about the library function that zlib ships: that is other C, with a faster path for whole words, and a C compiler builds it.
- **The checker follows one word.** It does not read a loop that ends at a zero byte in memory, as `strlcpy`'s does, or two loops inside each other, as `adler32_z` has. It has been used on crc32_z's plain translation only.
- The theorem gives the returned value and the number of steps. It says nothing of the memory, as before.
- `steps_crc.c` is not proved. Its results are compared with the processor's, not its every instruction, and a wrong COUNT would not show there; the reader's second interpreter is what speaks for the counts. And the processor is Rosetta 2 on a Mac.
- As before: clang at -O0 and the translator T are trusted, one byte takes one cell of 8 bytes, and `crc` and `len` are constants in the program.

## What a non-author read found, at 289b94ce
**It holds, with corrections.** The theorem, the checker, the controls and the measured numbers stood. The reader compared the premises with the old theorem's, tried wrong claims of their own on the checker, all refused, and a
second true table, accepted; and wrote a second interpreter on LLVM's decoder, which gives the committed count on 50 of 50 lengths. Wrong, and corrected here: a comment that said that NX3's program loops for ever; the
premises were missing from the first sentence; `cheap_main` was said to bound the machine; one count of runs; and six sentences that said too much or too little.
Not checked by the reader: the theorems under this one, clang and T, the model against a processor, and row 994.

**Build it again:** `./logged-build.sh NAME Brownfield.StepsControl Brownfield.S2B.X86WitCrSteps`, seconds when what they import is built; `python3 s4/steps_crc.py WORK`, 8 seconds.
