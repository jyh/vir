# PREDICTIONS-SUDO-P1-ARGS: the old loop of sudo 1.9.5p1, compiled with bounds checks, in terms of its arguments (row 1084)

Written 2026-12-22 by the 329th vir head, on local branch `brownfield-p1dom`, before any build of the file below.
The bug is CVE-2021-3156, public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**Why.** `p1c_ran` (row 1077) says what the checked loop does in terms of one pass over the bytes of `from` (`p1Out`). A reader wants it in terms of the arguments, as `p2j_ran_args` says it of the fixed loop. The non-author read (row 1080) counted what a caller sees: of 803 inputs with the caller's `size` the right text on 503, a wrong one with a normal return on 46, FAULT on 254. This row says which inputs are which.

**The price: 1 or 2 builds, and 1 for the reds.** `arg_clean` and `arg_hit` (SudoP1Spec.lean) speak of one argument as a list already, so two inductions over the list of arguments and one use of `p1c_ran` are all. The row stops at 4 builds.

## The object
`Brownfield/S2B/RanArgsUc.lean`. An argument is HIT if it ends in a backslash that no other backslash escapes (`hitsBug`).
1. `pass1_clean`: no argument is hit: one pass gives the right text, `spaced`.
2. `pass1_hit`: one is hit, and the pass gives a text all the same: then that text has a NUL at a place where the right one has the backslash, and both go on behind it.
3. `p1c_ran_args`: any arguments packed in `from`, anything behind them, `user_args` with room for the arguments and their NULs: the machine comes back, and
   - no argument is hit, the status is normal and the right text is in `user_args`; or
   - one is hit, and the status is FAULT, or it is normal and `user_args` has a NUL where the right text has a backslash;
   - and in every case `from`, the 512 cells in front of `user_args` and the M behind it are as they were.
4. A closed call.

## Predictions
| id | prediction |
|---|---|
| PA1 | The file is green within 2 builds. Each printed name on propext, Classical.choice and Quot.sound at most. |
| PA2 | The two cases exclude each other and one of them always holds: no premise says which. So with the room that the caller computes the right text comes back if and only if no argument is hit. |
| PA3 | It is not said when a hit ends in FAULT and when in a wrong text: that hangs on what lies behind the arguments. |
| PA4 (it can fail) | On the 803 calls of `s4/` with the caller's `size` (`s4/sudo_p1_args.py`, which runs the machine code): no argument is hit on 503, and these are the 503 with the right text; one is hit on 300, 46 of them with a normal return, and on each of the 46 a NUL stands in `user_args` where the right text has a backslash. |
| PA5 | Reds, one error each: `pass1_clean` without its premise; `p1c_ran_args` with 91 for the backslash's 92 in the second case; the closed call with the first case claimed. |
| PA6 | No Lean file that is there now is edited and no heartbeat limit is raised. |

*Known before the pin: 503, 46 and 254 are row 1080's. New is that `hitsBug` divides them so, and the place of the NUL.*

## What would show it wrong
An input whose last argument ends in a backslash and whose text is right all the same: the loop would have to write a backslash where it has skipped one.
