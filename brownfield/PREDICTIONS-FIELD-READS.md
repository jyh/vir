# PREDICTIONS-FIELD-READS: the same programs without the copies (STATUS-vir row 994)

Written 2026-12-19, before any Lean of this row was written and before the new program or its price was evaluated. The two numbers in PO5 are my hand count for NS6
(`PREDICTIONS-STEPS-CRC32.md`), which had taken field reads to be free, carried on.

## What row 992 found
The compiled crc32_z takes 939 steps for a byte, and most of them are copies. The compiler reads a C variable out of the dispatcher's argument by a chain `fst (snd (snd …))`. Each link is an
operand of its own, `take n a` or `drop n a`, whose code first copies all of `a`. So the first field behind a chain costs as much as everything that is behind it.

## The change
One pass over the compiled word program, between the compiler and the lowering: `take n` and `drop n` of a slice of the environment become the smaller slice. Nothing else is touched. It is a pass on operands,
`WOpd → WOpd`, carried through the code.

The proof that I expect to be enough:
1. Where the old operand has a value, or overflows, the new one does the same. (Where the old one is stuck the new one may have a value, so it is an implication, not an equality.)
2. So a run of the old program, step by step, is a run of the new one, with the same environments, the same memory, and the same number of word steps.
3. The old run ends with the answer, by `crc32_cv_compiled`. The word machine is deterministic, so the states of the new program's runs are the images of the old ones, and the conditions that the lowering
   needs at each state hold there because they held for the old run.
4. The lowering, its step counts (row 992) and the room bound (row 991) take any word program. The checker reads the new one as it read the old.

No file of a proof is edited, the compiler's included: the pass is a new file.

## Predictions
| id | prediction |
|---|---|
| PO1 | The pass and the theorem "the old program's finished run is a run of the new one" name no program and take less than 250 lines. |
| PO2 | `crc32_x86_fast`: the new program reaches the CRC-32 within a + b · len steps, under the premises of `crc32_x86_steps` with the new program in place of the old; propext, Classical.choice and Quot.sound at most. |
| PO3 | The checker of row 992 accepts a table of the same ten labels without any change to it. |
| PO4 | The new program has less than half as many instructions as the old one's 16,302. |
| PO5 | b is between 285 and 310, and a is at most 4,500. |
| PO6 | Its machine code gives zlib's value on the 693 runs of row 986, and no run is above its number. |
| PO7 | On the million bytes it takes less time than the old code, at least by a factor of 2. One measurement under Rosetta 2. |

## The controls, named before they are run
| id | the change | must fail in |
|---|---|---|
| PX1 | `drop n` of a slice keeps the old length | the lemma on operands (1.) |
| PX2 | `take n` of a slice of length m becomes length n, not the smaller of the two | the same |
| PX3 | the old claims' b, less one step, for the new program: b − 1 | the checker, evaluated by the kernel |

## What would show it wrong
- A condition of the lowering that holds for the old program's states and not for their images: then step 3 needs more than the old run.
- A chain that ends in something that is not a slice: then those copies stay, and b is above 310.

## Not claimed
No other change to the code. The pass is not inside the compiler: the compiler's own theorems are about the old program, and this is one more step behind it.
