# PREDICTIONS-PARAMS: one program for all calls (STATUS-vir row 997)

Written 2026-12-19, before any Lean of the proof was written. One measurement was made first, and is told here.

## The limit that this row is about
Every theorem of the layer says, for a C function f(p, len): for every len there is a program that computes f(·, len). `len` is a constant IN the program, so each call has code of its own. It is the first thing that
a reader asks about, and it is on every results page under "Limits".

## What was measured before the pin (runs bf-1124 and bf-1125)
18 of the 28 programs take scalar arguments, 1 to 5 of them; the other 10 have none. For each of the 18:
- the function table, which holds the loop, is the same for all values of the scalars; the kernel proves it with the scalars left as variables;
- each scalar occurs in the main code exactly once, as an immediate.

## The plan
The environment of the word machine is a list whose newest word comes first, and an operand counts from the front. So words put BEHIND the first environment disturb nothing. `P` is the main code with a read of
the word behind the environment in the place of each scalar; the caller passes the scalars as words behind the capabilities.
1. Generic: `inC xs d P` puts the words xs back in as immediates, d being the depth of the environment at each place. A Boolean, `okC`, checks on the closed code P that the depth is known everywhere.
2. Generic: a run of P with the words xs behind its first environment, and a run of `inC xs d P` without them, go in step: the same ends, the same memory, the same number of steps. After the jump into the table they are equal.
3. So the lowering's conditions pass from the one to the other, and the machine runs P to the same answer.
4. Per program: P is found by evaluation at marker values, and the kernel checks, with the scalars left as variables, that putting them back gives the compiled program. The program is the one after the pass of row 994.
5. A script writes the theorems for the 18 programs: `<T>_fn`, with ONE context, ONE program, both without a free variable, for all values of the scalars.

## Predictions
| id | prediction |
|---|---|
| PA1 | The generic part, steps 1 to 3, names no program and takes less than 350 lines. |
| PA2 | It is an equality of runs, not an implication as in row 994: for `okC` code the two step functions agree at every related pair of states, stuck ones included. |
| PA3 | `okC` accepts all 18, and the kernel finds the two main codes equal, the scalars being variables, for all 18. |
| PA4 | The theorems for the 18 programs (28 of the 42 theorems speak of them, if I count them rightly) come from the script with at most three repairs after their first build; the three standard axioms. |
| PA5 | The room grows by one word of ENV for each scalar, and by nothing else. |
| PA6 | P has one instruction more than the old program for each scalar, or fewer: a read from the environment is two instructions, an immediate is two. So the size is the same, to the instruction. |
| PA7 | As bytes: ONE image of `crc32_z`, nothing patched in it, gives zlib's value on all 693 runs. |

## The controls, named before they are run
| id | the change | must fail in |
|---|---|---|
| PB1 | the depth after a `store` counted as one word more instead of two | the step lemma |
| PB2 | crc and len exchanged in the list of words | the kernel's comparison of step 4 |
| PB3 | a P that reads the scalar at the wrong depth, one word off | `okC`, or the comparison |
| PB4 | as bytes: the caller passes another length than the buffer's | the answer is the CRC-32 of that other length, or the run ends in FAULT: the program really reads its argument |

## What would show it wrong
- A condition of the lowering on the first environment that the two added words break.
- A scalar that the translator puts into a block of the table after all, in a program that I did not count.

## Not claimed
Nothing about the capabilities: the pointers and their sizes are words of the first environment already. The convention of the call is our own, not the System V one.
