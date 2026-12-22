# PREDICTIONS-SUDO-P1-CHECKED: the old loop of sudo 1.9.5p1 compiled WITH bounds checks, on every input (row 1077)

Written 2026-12-22 by the 326th vir head, on local branch `brownfield-p1dom`, before any build of the objects below. The price is `PRICE-SUDO-P1-CHECKED.md`: 4 to 7 builds; the row stops at 6, and after the second build of object 1 if that one is not green.

## The objects
1. `Brownfield/S2B/CheckedEnd.lean`, which names no program. `fault_transfer`: two source terms with one S1 term fault together, and at the same store. `compile_fault_mem`: a source run that faults is matched by a word run that ends in `.fault` with a memory that is the source store's. `compile_x86_checked_mem` and `compile_x86_checked_fault`: the two ends at the machine for the lowering with checks (`lower3`), with memory and without the OVF end. `readback_cell_fault`.
2. `Brownfield/S2B/X86Uc.lean`: for the old loop's compiled term and any store around the two buffers: the machine returns, or it ends in FAULT, and which of the two is `p1Out`'s to say; in both cases every cell of the store around is as it was.
3. `Brownfield/S2B/RanUc.lean`: `p1c_ran`, the same in raw cells at the addresses where `s4/` ran the code, with the 512 cells in front of `user_args` and any number of cells behind it; `p1c_prog`: the program that `s4/EmitSudo.lean` prints as `origchk` is this one; closed calls.
4. The reds.

## Predictions
| id | prediction |
|---|---|
| OC1 | Object 1 is green within 2 builds, the row within 6. Each printed name on propext, Classical.choice and Quot.sound at most. |
| OC2 | `p1c_ran` asks nothing of what the arguments say. Its premises are those of `p1_ran` without the text and its room, and with a `from` and a `user_args` of at least one cell each. |
| OC3 | The room for the frames is that of the program without checks, 400 bytes and 56: the checks take no frame. |
| OC4 | Closed calls, no premise left, on `p1_ran_closed`'s own machine (`from` holds `\` NUL `a` NUL, four cells of `user_args`): k = 1 ends with status 0 and 0, 97, 0 in the buffer, the wrong text, as without checks; k = 2, the true number of arguments, ends with status 1, FAULT. |
| OC5 (it can fail) | Of the 1,003 inputs of `s4/` the first end is said of 562 and the second of 441 (the 29 with `size` 0 are among the 441: they have a buffer of no cell and are not covered, so 412 are). The machine code ends as the theorem says on each that is covered, and the cells in front of `user_args` and behind it hold the runner's pattern on each. |
| OC6 | Reds, one error each: status 0 for the call with k = 2; `lower3u`'s program in the place of `lower3`'s; the end FAULT said of a call whose text fits. |
| OC7 | No Lean file that is there now is edited and no heartbeat limit is raised. |

*OC5's counts are partly known: 562 and 441 are row 1068's, and that the checked program ends in FAULT on the 441 is SD6 of `s4/RESULTS-S4-SUDO.md`. New is the split by the theorem's premises (412 is a subtraction made here, not a count) and that the marks are compared with the theorem's own claim.*

## What would show it wrong
A faulting run whose store the compiler's simulation has lost: then the memory at the fault cannot be said, and with it nothing about the cells around. Or a fault in the source that the typed twin of the term does not have: the two terms share one S1 term, and `fault_transfer` has to exclude that the twin comes to a `ret` whose atom has no value.
