# RESULTS: the `_fn` theorems at a closed call (STATUS-vir row 998)

The predictions are `PREDICTIONS-FN-CLOSED.md`, pinned at a75d69df before any Lean of this row was built.

**In one line:** the 27 theorems of row 997, one program for all values of the scalar arguments, and `crc32_x86_fn_steps` of row 999 are each applied to closed arguments, with no premise left. So their start state, the scalars as words behind the
capabilities, exists together with everything else that they ask for.

## How
`driver_behind` (Brownfield/Behind.lean), generic: from a start state with the words ρ₀ at the first environment, one with ρ₀ and then xs, the environment beginning 8 bytes lower for each new word. The words are written into ENV, and the layout's
own conditions keep ENV apart from the stack, the buffer, the control block and every live cell, so nothing else that a start state speaks of changes.
`closed_call_behind NEW as NAME from TERM behind x y` (Brownfield/ClosedBehind.lean) is `closed_call` of row 993 with that step: the old call's layout and state are replaced, and the words are the old call's own values of x and y.
`tools/mk_fn_closed.py` writes the 18 files `S2B/FnClosed*.lean`.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| FN1 | nothing needed but the old call, the layout, and the room for the words; less than 130 lines | **HOLDS** | 113 lines |
| FN2 | 27 calls and one for the number of steps, the three standard axioms | **HOLDS** | 28, run bf-1140, EXIT=0; and 29 in run bf-1142, with the corollary on musl's fix, after the theorems got their smaller room |
| FN3 | decided anew: the room alone | **HOLDS** | `hEnv` and `hStk` in all 28 |
| FN4 | under a minute, no process over 6 GB | **HOLDS** | 45 seconds, 1.6 GB |
| FY1 | control: the scalars exchanged | the kernel refuses it | it does, at the start state (bf-1139); the unchanged call beside it is made |
| FY2 | control: no condition on the room for the new words | the proof fails at `envlo_le_env0` | it does, there and nowhere else |

Two builds failed first: bf-1135, a term that had to be named in the lemma, and bf-1138, `adler32_z`, whose length is a natural number in its theorem.

## Limits
One call for each theorem, at the old call's input, a text of one to four bytes, or the like. It shows that the premises can be met together, not for which other inputs they can. No non-author read yet.

**Build it again:** `python3 -I tools/mk_fn_closed.py --check`, then `./logged-build.sh NAME` with the 18 modules `Brownfield.S2B.FnClosed*`: under a minute when what they import is built.
