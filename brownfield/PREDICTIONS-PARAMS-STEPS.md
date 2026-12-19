# PREDICTIONS-PARAMS-STEPS: how soon the one program of `crc32_z` answers (STATUS-vir row 999)

Written 2026-12-19, before any Lean of this row was given to the compiler.

Row 994 proves that the compiled `crc32_z` after its pass answers within 3,458 + 296 · len steps of the x86 model, for the program that has crc and len in its code. Row 997 has one program for all crc and len, and no number of steps.
Its run and the old one go step for step (`rel_step`). What is missing is that a step costs the same in both.

**The plan.** The price of a step depends on the code alone: on the operands' widths and prices. Where the one program reads a word behind its environment, two instructions, the other has an immediate of one word, two
instructions. So the prices are equal, the priced run of row 994 is a priced run of the one program, and the lowering of row 997 takes it. The checker of row 992 is not run again: `f_cheap`, its result for row 994's program, is used as it stands.

| id | prediction |
|---|---|
| PT1 | The generic part, that the prices are equal and the composition with a number, takes less than 160 lines and names no program. |
| PT2 | `crc32_x86_fn_steps`: the premises of `crc32_x86_fn`, none added, and the answer within 3,458 + 296 · len steps, the same number; the three standard axioms. |
| PT3 | As bytes: on each of the 693 runs the one image takes exactly as many instructions as row 994's program took, the count in `s4/S4-CRC-FAST-STEPS.tsv`. |

| control | the change | must fail in |
|---|---|---|
| PU1 | 3,457 in place of 3,458 | the last step of the proof of PT2 |
| PU2 | a read behind the environment of two words where the list has one left | `okC`; and without `okC` the prices differ, which is shown on one operand |

Not claimed: a number for any other program. The step is generic, but each needs a bound like `f_cheap` first (row 996).
