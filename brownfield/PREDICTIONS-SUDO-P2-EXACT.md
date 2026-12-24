# PREDICTIONS-SUDO-P2-EXACT: the exact domain of the FIXED loop of sudo 1.9.5p2, as a theorem (row 1071)

Written 2026-12-21 by the 322nd vir head, on local branch `brownfield-p1dom`, before any build of the objects below. The claim was written and measured by another head (RESULTS-SUDO-P2-DOMAIN, row 1066), and its non-author read (row 1070) is mine: 0 of 65,535 + 40,000 cases differ. The source's term only: T's `--movechk` term of
object-SUDO/unescape_packed_fixed.c, the one of row 552 (`eUnescPacked`). x86 is not touched. The row stops at 10 builds.

## The claims
`from` is ANY Lf cells, `user_args` any Lu cells, `size` any number, k any number that is not 0 as a 64-bit word. `cells` = `bsR fr ff Lf 0`, D = `size` as a word, K = k as a word. `p2Out cells K` = (S, done): the bytes that the loop would write with room without end, and whether the K arguments come to their end.

| name | says |
|---|---|
| `p2_safe_iff` | no state of the run faults if and only if done and |S| ≤ Lu, or D < |S| and D ≤ Lu |
| `p2_safe_iff_fits` | where D ≤ Lu: if and only if `from` holds at least K NULs, or D < |S| |
| `p2_runs` | then the run returns: `user_args` with S in it, its last byte made a NUL, if done and |S| ≤ D; else NULL, with the first D bytes of S in the buffer. `from` is as it was, and so is what lies behind the bytes written |
| `p2_fault_is_behind` | every state that faults is a refused load of the FIRST cell behind one of the two buffers |
| `p2_value` | row 552's theorem, word for word, as an instance |
| `p2_callers_size` | with a size of at least the arguments' lengths and one more for each, as sudo's caller computes it, and at most the buffer: the right text, never NULL |
| `p1_safe_p2_safe` | D ≤ Lu: on every store on which the OLD loop is safe the fixed one is |
| `p1_p2_same_iff` | D = Lu, and the old loop safe: both runs end, and with the same answer and the same cells of `user_args` if and only if no argument ends in an unescaped backslash |

## The objects
1. `Brownfield/SudoP2Spec.lean`, lists only: `p2Out` and its equations; done is K ≤ the NULs; `join_text`: where the arguments are there, S is `joinS`; `joinS_length`; `seg_of_count`, from the read of row 1062.
2. `Brownfield/SudoP2Exact.lean`: the blocks as steps for any post, out of row 552's texts; four doors (blocks 3, 5, 12, 15); `faultise`; two inductions over the cells of `from`; the claims; closed instances on both sides.
3. `attempts/SudoP2SpecCheck.lean`, by a tool: the Lean `p2Out` against the tool's `p2out` on every string over {NUL, a, backslash, space} of length 0 to 5, k from 0 to 3.
4. `attempts/SudoP2ExactRed.lean`.

## Predictions
| id | prediction |
|---|---|
| SZ1 | 1 is green within 3 builds and 2 within 6; the row within 10. Each printed name on propext, Classical.choice and Quot.sound at most. |
| SZ2 | `faultise` takes every step and every door that it is given. The two tests of the room are ONE step each, with a premise for either side: in the run that faults the side of NULL is empty. No new twin is needed. |
| SZ3 | No Lean file and no tool that is there now is edited; no heartbeat limit is raised. |
| SZ4 | Row 552's statement comes out as an instance with its own premises, none added. |
| SZ5 | Closed instances: `\` NUL `x` NUL with k = 2 and 4 cells returns 92, 32, 120, 0. With k = 3, one argument more than there is: 3 cells and `size` 3 return NULL with 92, 32, 120; 4 cells and `size` 4 fault. With k = 2, `size` 4 and 3 cells it faults. |
| SZ6 | The Lean spec and the tool's agree on all 5,460 cases, and one wrong row in the table is refused. |
| SZ7 (it can fail) | Reds, one error each: "safe if and only if at least K NULs are there" (the queue row's guess); D ≤ |S| for D < |S|; the door of block 12 at the last cell of `user_args`; a backslash before a NUL that passes over it; a safe run claimed of k = 3 with 4 cells. |

## What would show it wrong
The state of the run at a full buffer. The loop writes nothing there and returns, so the induction must carry t ≤ D as well as t ≤ Lu, and where D > Lu the second must come from |S| ≤ Lu alone. If either order of the two tests in a block were not as the claim has it, the last cell of `from` with a backslash in it would show it (row 1070: 546 cases of the census turn on this).

## Addendum 1 (2026-12-21, the 323rd head; before any build of the reds)
`attempts/SudoP2ExactRed.lean`, five errors and no sixth: 18 (ZR1) and 25 (ZR2), a type mismatch at the term; 30 (ZR3), `omega`; 34 (ZR4) and 39 (ZR5), `decide` on a false proposition.
`attempts/SudoP2SpecCheck.lean`: green. `tools/check_generated.py` gets one line, the new compare mode in its list, as each new generator does: SZ3 is about the row's objects and says "no tool", so by its letter that line breaks it, and the results page will say so.
