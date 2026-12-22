# PREDICTIONS-STEPS-P2-ANY: how soon the hardened fixed loop of sudo 1.9.5p2 returns, on its whole domain (row 1079)

Written 2026-12-22 by the 327th vir head, on local branch `brownfield-p1dom`, before any build of the files below and before `s4/steps_sudo_any.py` was run. It begins with the price that the row asked for.

`p2j_ran` (row 1075) says what the compiled loop leaves in memory for any bytes, any `size` and any k on which the source is safe. It says "after some number of steps". `unesc_x86j_steps` (row 1017) gives a number, 22,121 + 19,187 for each cell of `from`, but only where the k arguments are all there, and it says nothing of memory.

## The price
**The two questions of the row.** Is the counted twin made block by block? No: it is there. `uj_cheap` bounds every run of the word program by its labels, checked by the kernel, and has no premise on the arguments. Does the domain enter only at the end? Yes, in three places of `unesc_x86j_steps`: that the source returns, that it does not fault, and what it returns. Each has its twin on the whole domain (`p2_halts_any`, `p2_noFault_any`, `p2_typed_any`, row 1074).

**What is missing** is one lemma that names no program: the answer, the memory and the number at ONE state of the machine. `compile_x86_mem` has the first two, `s3_refines_n` has the third, and both start from the same run of the word program.

**2 to 4 builds,** the row's stop stays at 6. The files come from one generator, `tools/mk_any_steps.py`, which cuts each text from the theorem that it widens.

| file | what is new | from |
|---|---|---|
| `Brownfield/S2B/MemSteps.lean` | `compile_x86_mem_steps`: a bound B on the word runs gives the answer and the final memory within B + 3 steps | ComposeMemT.lean |
| `Brownfield/S2B/X86UjAnySteps.lean` | `p2_x86j_any_out_steps` | X86UjAny.lean |
| `Brownfield/S2B/RanUjSteps.lean` | `p2j_ran_steps`, `p2j_ran_args_steps` (the call that sudo itself makes), and a closed call | RanUj.lean, RanArgs.lean |

## Predictions
| id | prediction |
|---|---|
| SA1 | The three files are green within 2 builds, the row within 4. Each printed name on propext, Classical.choice and Quot.sound at most. |
| SA2 | No premise is added: up to the name and the number, the statements of `p2_x86j_any_out_steps`, `p2j_ran_steps` and `p2j_ran_args_steps` are those of the theorems without a number, text for text. |
| SA3 | The number is the old one, 22,121 + 19,187 for each cell of `from`. The wider domain costs nothing. |
| SA4 | The closed call, the two arguments `\` and `a` with `size` 4, is back within 98,869 steps with the right text, and no premise is left. |
| SA5 | Reds, one error each: the number one less, in the generic lemma (`B + 2`), in the program's theorem (22,120) and in the closed call (98,868). |
| SA6 (it can fail) | On calls that only the wider domain has (k one more than the arguments that are there, `size` one less than the text; the buffers are those of `s4/`), the processor and the interpreter leave the same record, the answer is NULL, and no run takes more steps than the number. With half the rate some do. |
| SA7 | No Lean file that is there now is edited and no heartbeat limit is raised. |

*Known before the pin, so no prediction:* on the inputs that were counted in row 1043, 980 with a `size` of at least 1, none is above the number, and the largest share of it is 0.763. The k arguments are there on each of them.

## What would show it wrong
A step of the number's proof that uses the old domain where I did not see it. Or a run in the wider domain that is longer than the number: the interpreter would show it, and then one of the two is wrong about the program.

## Limits, known now
- The number counts all cells of `from`, those behind the k arguments too. `unesc_x86j_steps_z` counts only the bytes up to the last NUL and has the old domain.
- It is an upper bound: the dearest path for each byte, taken for all.
- Steps of the x86 model, one for each instruction; not time.
