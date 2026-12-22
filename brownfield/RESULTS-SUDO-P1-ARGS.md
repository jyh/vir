# RESULTS-SUDO-P1-ARGS: the old loop of sudo 1.9.5p1, compiled with bounds checks, in terms of its arguments (row 1084)

Scored 2026-12-22 by the 329th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P1-ARGS (33aef56a). Two Lean runs: bf-1443, the file green at its first build, and bf-1445, the reds. Read on the same day by the 330th head, who wrote none of it (row 1088): the statements hold and no score changes. What that read put in is marked *row 1088*.
The bug is CVE-2021-3156, public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**In one sentence** (`p1c_ran_args`): pack any arguments, one at least, into `from`, put anything behind them, 2^20 cells in all at most, give `user_args` the room that sudo's caller computes, or more, up to 2^20 cells, and call the checked code: if no argument ends in an unescaped backslash, the right text comes back; if one does, the status is FAULT, or the return is normal and the text is wrong, with a NUL at a place where the right one has a backslash; and in every case `from`, the 512 cells in front of `user_args` and any number behind it, up to 2^20, hold what they held.

The right text is each argument without its escapes, with a space between two and a NUL at the end (`spaced`, whose last space the NUL replaces). An escape, read from the left, is a backslash with a byte behind it that is not white space: the backslash goes and the byte stays. In front of white space, and at an argument's end, a backslash stays. That text is what the fixed loop of 1.9.5p2 writes for the same call (`p2j_ran_args`). (*Row 1088:* this line and the two bounds of 2^20 were missing. *Row 1089:* it did not say which backslashes stay; and the theorem says that the NUL stands where the right text has a backslash, not that it is the one at the argument's end.)

So with that room no input makes the checked loop change `from` or one of those cells around `user_args`, and the right text comes back exactly where the bug is not met.

## The theorems (`Brownfield/S2B/RanArgsUc.lean`)
| name | what it says |
|---|---|
| `pass1_clean` | no argument is hit: one pass over the packed arguments gives the right text, whatever lies behind them |
| `pass1_hit` | one is hit, and the pass gives a text all the same: it has a NUL where the right one has the backslash, and both go on behind it |
| `p1c_ran_args` | the sentence above, from raw cells to raw cells, at the addresses where `s4/` ran the code |
| `p1c_args_closed` | the arguments `\` and `a`, no premise left |

"Hit" is `hitsBug`: the argument ends in a backslash that no other backslash escapes.

## Scores
| id | verdict | measured |
|---|---|---|
| PA1 | **HOLDS** | green at the first build; the four names on propext, Classical.choice and Quot.sound at most |
| PA2 | **HOLDS** | the two cases are `∀ a ∈ as, hitsBug a = false` and `∃ a ∈ as, hitsBug a = true`, and no premise asks for either |
| PA3 | **HOLDS** | the second case is an "or", and the docstring says so |
| PA4 | **HOLDS** | `s4/sudo_p1_args.py`, `logs/sudo1084-args-001.log`: of 803 calls 503 have no hit, and the right text came back on those and on no other; 300 have one: FAULT on 254, a normal return on 46, and on each of the 46 a NUL stands where the right text has a backslash. Nothing around the buffer changed on any. (The runner starts `user_args` as zeros, so here a NUL is a cell that holds 0, written or not; *row 1088*.) The control: no such NUL on the 503, of which 239 have a backslash in the right text |
| PA5 | **HOLDS, one of the three is weak** | bf-1445 `saltbuild EXIT=1`, three errors, at 24, 82 and 114 as pinned. The one at 24 is a refusal: `decide` will not judge a variable. That the premise is needed is `pass1_hit`, not this red |
| PA6 | **HOLDS** | one new Lean file; no limit raised |

## What it is not
- It does not say how far `user_args` is right when an argument is hit. *Row 1100:* `p1c_ran_args_full` does, from the same premises: at both ends it is the right text up to the NUL that stands for the backslash (`RESULTS-SUDO-BUFFER.md`).
- It does not say when a hit ends in FAULT and when in a wrong text. That hangs on the bytes behind the arguments.
- It is not sudo's own call: sudo hands its loop one pointer for each argument, and here the arguments lie one behind the other in one buffer (`s4/RESULTS-S4-SUDO.md`, Limits).
- "The room that the caller computes" is a premise, `(packed as).length ≤ Lu`. In a smaller buffer the first case need not hold; `p1c_ran` covers those calls.
- The machine is x86lean's model. The 803 runs were under Rosetta 2, not on an x86-64 processor.
