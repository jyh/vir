# RESULTS: one program for all calls (STATUS-vir row 997)

The predictions are `PREDICTIONS-PARAMS.md`, pinned at edfa8cd5 before any Lean of the proof was written. No file of an earlier row is edited, but for lines that point here.

**In one line:** until now the scalar arguments of a C function, a length above all, were constants in its compiled code, so each call had a program of its own. For the 18 programs of the layer that have such
arguments there is now ONE program each: 27 theorems `…_fn` say that it reaches its answer for all values of them that the old theorem admits, the caller passing them as words. The premises are the old theorem's, the same room included.

**What "answer" covers**, as before: 9 of the 27, the ones named `…_out_fn`, give the returned value and the cells afterwards; the other 18 give the returned value alone. For `strlcpy` that is the length, and for sudo's loop mostly a constant.

**Which values are admitted** is the old theorem's business, and it is often narrow. `crc32_z`: every crc, and a length that the buffer has. musl: the "scalars" are two C pointers, as offsets into the message, and the size of the output, which must be the size of its buffer. sudo: the number of strings, not zero, and a size tied to the buffer and in some theorems to the text. c-ares: five 32-bit values, and the size of the heap's block follows from one of them. The toy sum: a 32-bit number, passed sign-extended.

## What changed in a statement
| | `crc32_x86_fast` (row 994), `…_fast` (row 995) | `crc32_x86_fn` (S2B/FnCv.lean), `…_fn` |
|---|---|---|
| the program | a function of crc and len: `optC (lower2T … (eTy crc len) …)` | two closed terms, `cvFnT` and `cvFnP` |
| the facts about the program: its size, its needs, its addresses | one for each crc and len | one, for all calls |
| what the caller puts at the first environment | the two capabilities: the table's address and size, the buffer's address and size | the same, and then crc and len |
| the room | 258 words of ENV below env0 | 258. The two arguments are two words more above it |
| the answer | the CRC-32 | the same |

## How
1. **Words behind the first environment disturb nothing.** The newest word of an environment comes first and an operand counts from the front. A read behind the environment gives what an immediate gave before.
2. **`rel_step`** (Brownfield/Params.lean), generic: a run with the words behind it, and a run of the same code with the words put in as immediates, go step for step together: the same memory, the same ends, and stuck in the same places. From the first
   jump into the function's table on they are the same run. A Boolean on the code, `okC`, checks that the depth of the environment is known at every place.
3. **`compile_x86_mem_fn`, `compile_x86_noovf_fn`** (Brownfield/ParamsX86.lean), generic: the composition that every x86 theorem of the layer applies, for such a program.
4. **Per program, two equations that the kernel checks with the arguments left as variables:** the table is the same for all of them, and the main code with the arguments put in is the compiled program. `tools/mk_fn.py` writes them and
   the theorems; a proof is the old x86 proof with the new composition. How the code was found, at marker values, is not trusted: `outC` is not in any statement but the definition of the program.

The 10 other programs of the layer have no scalar argument: they were one program each already.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| PA1 | the generic part, no program named, less than 350 lines | **FALSE** in the length | 471: Params.lean 331, 25 of them for finding the code, and ParamsX86.lean 140 |
| PA2 | an equality of steps, stuck states included | **HOLDS** | `rel_step`, in both directions |
| PA3 | `okC` and the two equations for all 18 | **HOLDS** | 18 of 18 |
| PA4 | 28 of the 42 theorems; three repairs; standard axioms | **HOLDS**, but for the count in it, which is **FALSE** | 27 theorems, not 28, and the corollary on musl's fix: run of record bf-1141, EXIT=0, with the smaller room; the first green run was bf-1129, 16 seconds, after one repair (a namespace, bf-1128). Both generic files were green at their first build |
| PA5 | one word of ENV more for each argument, nothing else | **FALSE** | none more: the kernel finds the old number enough for 18 of 18, because the widest block is in the table. The script had added the words, and this row said HOLDS, until the reader tried it without them. What grows is above env0: the arguments themselves |
| PA6 | the same size, to the instruction | **HOLDS** | 18 of 18 (bf-1131, bf-1132, `tools/mk_fn_sizes.py`) |
| PA7 | one image of `crc32_z`, nothing patched, zlib's value on 693 runs | **HOLDS** | 693 of 693; 14,117 bytes, 3,210 of 3,210 instructions decoded as Lean has them. Runs `s4/logs/s4cn-001.log` and `s4cn-003.log`, which counts too |

## The controls
| id | the change | predicted | what happened |
|---|---|---|---|
| PB1 | after a `store` the depth grows by one word, not two | the step lemma | `rel_step`, at the store (bf-1130); the unchanged text beside it has no error |
| PB2 | crc and len exchanged | the kernel's comparison | refused |
| PB3 | reads one word too deep | `okC`, or the comparison | both: `okC` is proved false, and the comparison is refused |
| PB4 | as bytes: the caller says one byte less than the buffer has | the CRC-32 of the shorter text, or FAULT | the shorter text's on 681 of 681. On 40 of them the two CRCs are equal: a text of zeros with the register at zero, where CRC-32 does not see another zero |

## How soon: the one program of `crc32_z` (STATUS-vir row 999)
Predictions: `PREDICTIONS-PARAMS-STEPS.md`, pinned at 3d9c96be. A read of one word behind the environment and an immediate of one word take two instructions each, so a step costs the same in both runs (`cost_inC`), and the priced runs of
row 994 are priced runs of the one program. **`crc32_x86_fn_steps`**: `crc32_x86_fn`'s statement, and the answer is there within **3,458 + 296 · len** steps of the x86 model, the number of row 994.

| id | prediction (short) | verdict | measured |
|---|---|---|---|
| PT1 | the generic part in less than 160 lines | **HOLDS** | 128 (Brownfield/ParamsSteps.lean) |
| PT2 | no premise added, the same number, the standard axioms | **HOLDS** | run bf-1133, EXIT=0 at its first build |
| PT3 | as bytes, exactly the instructions that row 994's program took, on each run | **HOLDS** | 693 of 693; 435,271,307 in all. Run `s4/logs/s4cn-002.log` |
| PU1 | control: 3,457 | the last step fails | it does, and nowhere else (bf-1134) |
| PU2 | control: a read of two words where one is left | `okC`, and the prices differ | `okO` is false, and the prices are 2 and 4: proved in the same file |

## Limits
- The premises are met at a closed call for each of the 27, for the corollary and for `crc32_x86_fn_steps`: `RESULTS-FN-CLOSED.md` (row 998), later on the same day.
- **A number of steps** is proved for `crc32_z` only (above).
- **A program is still no drop-in replacement.** The call's convention is our own: a control block, our own stacks, the arguments as words at the first environment, one byte of data in 8 bytes of memory.
- As before: clang at -O0 and the translator T are trusted; the machine is the Lean model of x86-64; the byte runs were on a Mac, under Rosetta 2.

## What a non-author read found
One reader, at 62071bcc: one closed program, compared as terms in 27 of 27; no theorem is false, vacuous or about another program; the byte runs repeated, and wrong when the arguments are exchanged or left out. Corrected here: PA5, which was false, and the
27 theorems ask for less room now; what "answer" covers; which values are admitted; the missing corollary; three scripts that were not in the tree. The corrections, and the theorems in their present form, are later than the read.
The reader also met all premises of `crc32_x86_fn` for every crc and every length up to 2 at once, with one program.

**Build it again:** `python3 -I tools/mk_fn.py --check`, then `./logged-build.sh NAME` with the 18 modules `Brownfield.S2B.Fn*`: half a minute when what they import is built. `XED=… SALTBUILD=… brownfield/s4/s4-crc-fn.sh NAME WORK`: the runs and the counts, under two minutes. `tools/mk_args_audit.py` writes the audits bf-1124 and bf-1125, `tools/mk_fn_steps.py` the file of row 999 and its controls.
