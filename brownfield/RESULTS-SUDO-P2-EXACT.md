# RESULTS-SUDO-P2-EXACT: exactly where the FIXED loop of sudo 1.9.5p2 is safe, as a theorem (row 1071)

Scored 2026-12-22 by the 323rd vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P2-EXACT (bfad4fc0; Addendum 1 before the red build). The files were written by the 322nd head. Three builds: bf-1417 green, both files at their first build; bf-1419 the reds; bf-1420 the spec check.
The function is the loop as sudo has had it since January 2021, in the packed form of `object-SUDO/unescape_packed_fixed.c`.

**In one sentence** (`p2_safe_iff_fits`): for any bytes in `from`, any k that is not 0 as a word and any `size` that is at most the cells of `user_args`, no state of the run faults if and only if `from` holds at least k NULs, or the room runs out before `from` does; in the second case it returns NULL.

RESULTS-SUDO-P2-DOMAIN found this on 65,535 small cases and priced the theorem at 5 to 8 builds.

## The theorems
`Brownfield/SudoP2Exact.lean`, over T's `--movechk` term of the loop (`eUnescPacked`). D is `size` as a word, K is k as a word, Lu the cells of `user_args`; S is the text that one pass over `from` gives for K arguments (`p2Out`, in `Brownfield/SudoP2Spec.lean`), and "done" says that the K arguments come to their end.

| name | what it says |
|---|---|
| `p2_safe_iff` | no state of the run faults if and only if it is done and S fits `user_args`, or D is less than the length of S and at most Lu. Any `size`, larger than the buffer too |
| `p2_safe_iff_fits` | the sentence above |
| `p2_runs` | on that domain the run returns: `user_args`, with S in it and its last byte made a NUL, if it is done and S fits D; else NULL, with the first D bytes of S in the buffer. `from` and the cells behind what is written are as they were |
| `p2_fault_is_behind` | every state that faults is a refused load of the first cell behind `from` or behind `user_args` |
| `p2_value` | row 552's `unesc_packed_value`, the same statement token for token, as an instance |
| `p2_callers_size` | with a `size` of at least each argument's length and one more, and a buffer that has it, the loop's result is the right text and not NULL. *(12-22, row 1073: a `Triple`, as `p2_value` is: no state faults, and what a run that returns leaves. That it does return is `p2_callers_size_runs`)* |
| `p1_safe_p2_safe` | with D at most Lu: on every store on which the old loop is safe, the fixed one is |
| `p1_p2_same_iff` | with D = Lu, the k arguments there and the old loop safe: both return, and with the same answer and the same cells of `user_args` if and only if no argument ends in an unescaped backslash. *(12-22, row 1073: the answer is never what differs. Wherever the old loop is safe with D = Lu, both return `user_args` (`p1_safe_p2_answers`), so the fixed loop returns NULL only where the old one faults (`null_only_for_faults`))* |

**What the fix buys, in these terms.** For the old loop safety depends on what the arguments say (`p1_safe_iff`). For the fixed one, once the k NULs are there and `size` is true, it does not depend on it at all. And the last row is the bug itself, seen from the other side: where the old loop does no damage to memory, a backslash at the end of an argument is the only thing that makes the two differ.

## Closed instances (`from` is `\` NUL `x` NUL; no premise left)
| name | k, `size`, cells of `user_args` | |
|---|---|---|
| `p2_V1` | 2, 4, 4 | returns `user_args` with 92, 32, 120, 0 |
| `p2_short_null` | 3, 3, 3 | one argument more than there is; the room runs out first: NULL, with 92, 32, 120 in the buffer |
| `p2_short_fault` | 3, 4, 4 | the same with one cell more: some state faults |
| `p2_lie_fault` | 2, 4, 3 | the arguments are there and `size` is one more than the buffer: some state faults |

## Scores
| id | verdict | measured |
|---|---|---|
| SZ1 | **HOLDS** | both files green at bf-1417, their first build; the row took 3 builds of 10. The 16 printed theorems on propext, Classical.choice and Quot.sound at most |
| SZ2 | **HOLDS** | `faultise` took the 16 steps and the 4 doors; the two tests of the room (`s10`, `s13`) are one step each; no new twin |
| SZ3 | **HOLDS but for one line** | no Lean file that was there is edited and no heartbeat limit is raised (`git diff --diff-filter=MDR` from the pin). One tool is: `tools/check_generated.py` has the new compare mode in its list, and the prediction said "no tool" |
| SZ4 | **HOLDS** | `p2_value` against `unesc_packed_value`: 89 tokens, the same 89; no premise added |
| SZ5 | **HOLDS** | the four above |
| SZ6 | **HOLDS** | bf-1420: the Lean `p2Out` and the tool's agree on 1,365 strings with k = 0 to 3, 5,460 results, and one wrong row is refused at each of four places (`spec_is_the_tools`) |
| SZ7 | **HOLDS** | bf-1419: five errors, at 18, 25, 30, 34 and 39, each of the kind pinned |

## What it is not
- The loop in packed form over T's term, not sudo and not its machine code. T is tested, not proved. No x86 statement is made here; row 1068's are about the old loop. *(12-22, row 1074: over the two terms that are compiled the same holds, and at the machine: `RESULTS-SUDO-P2-EXACT-C.md`.)*
- **It still trusts its caller for two things,** and `p2_short_fault` and `p2_lie_fault` show both: that k NULs are there, and that `size` is no more than the buffer. The C cannot check either one.
- "Behind `user_args`" is a refused load because T asks for the cell before `to++` writes there; the C has only the write.
- `p1_p2_same_iff` compares the two where the k arguments are there. It says nothing of stores on which the old loop is not safe: there the old one has no result to compare.
- k = 0 is left out: both loops then write in front of `user_args`.
- A cell of 64 bits holds one byte.
- *Read by another head the same day (row 1073): the statements hold and no score changes. The read's theorems are in `attempts/Read1073Probe.lean` (bf-1425): the three named above, the exact domain with any store around the two buffers (`p2_safe_iff_frame`), and a closed call that both loops survive and that tells them apart (`both_k1`: the old one leaves 0, 120, 0 and the fixed one 92, 0).*
