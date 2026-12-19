# RESULTS: one program for all calls (STATUS-vir row 997)

The predictions are `PREDICTIONS-PARAMS.md`, pinned at edfa8cd5 before any Lean of the proof was written. No file of an earlier row is edited, but for lines that point here.

**In one line:** until now the scalar arguments of a C function, a length above all, were constants in its compiled code, so each call had a program of its own. For the 18 programs of the layer that have such
arguments there is now ONE program each: 27 theorems `…_fn` say that it reaches the answer for all values of them that the old theorem admits, the caller passing them as words. The premises are the old theorem's, with one word more of room for each argument.

## What changed in a statement
| | `crc32_x86_fast` (row 994), `…_fast` (row 995) | `crc32_x86_fn` (S2B/FnCv.lean), `…_fn` |
|---|---|---|
| the program | a function of crc and len: `optC (lower2T … (eTy crc len) …)` | two closed terms, `cvFnT` and `cvFnP` |
| the facts about the program: its size, its needs, its addresses | one for each crc and len | one, for all calls |
| what the caller puts at the first environment | the two capabilities: the table's address and size, the buffer's address and size | the same, and then crc and len |
| the room | 258 words of ENV | 260 |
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
| PA4 | 28 of the 42 theorems; three repairs; standard axioms | **HOLDS**, but for the count in it, which is **FALSE** | 27 theorems, not 28: run bf-1129, EXIT=0, 16 seconds; one repair (a namespace, bf-1128). Both generic files were green at their first build |
| PA5 | one word of ENV more for each argument, nothing else | **HOLDS** | in all 27; the stack's number is unchanged |
| PA6 | the same size, to the instruction | **HOLDS** | 18 of 18 (bf-1131, bf-1132) |
| PA7 | one image of `crc32_z`, nothing patched, zlib's value on 693 runs | **HOLDS** | 693 of 693; 14,117 bytes, 3,210 of 3,210 instructions decoded as Lean has them. Run `s4/logs/s4cn-001.log` |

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
- **The premises of the 27 theorems were not tried at a closed call**: the start state has words that the old closed calls do not have. The byte runs build such a state on the machine, 693 times.
- **A number of steps** is proved for `crc32_z` only (below).
- **A program is still no drop-in replacement.** The call's convention is our own: a control block, our own stacks, the arguments as words at the first environment, one byte of data in 8 bytes of memory.
- Which values the premises admit is unchanged. For `crc32_z`: a length that the buffer has.
- As before: clang at -O0 and the translator T are trusted; the machine is the Lean model of x86-64; the byte runs were on a Mac, under Rosetta 2.
- No non-author read yet.

**Build it again:** `python3 -I tools/mk_fn.py --check`, then `./logged-build.sh NAME` with the 18 modules `Brownfield.S2B.Fn*`: half a minute when what they import is built. `XED=… SALTBUILD=… brownfield/s4/s4-crc-fn.sh NAME WORK`: under a minute.
