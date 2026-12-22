# PREDICTIONS-SUDO-P1-EXACT: the exact domain of sudo 1.9.5p1's loop, as a theorem (row 1061)

Written 2026-12-21 by the 320th vir head, on local branch `brownfield-p1dom`, before any build of the objects below. The spec was written and measured by another head (RESULTS-SUDO-P1-DOMAIN, row 1059); its non-author read came first and holds it, with one sentence
corrected (k ≥ 1). The source's term only: T's `--movechk` term of object-SUDO/unescape_packed.c, the one of row 704. x86 is not touched. The row stops at 12 builds.

## The claims
`from` is ANY Lf cells and `user_args` any Lu cells; the parameters `size` and `k` are any, with k ≠ 0 as a 64-bit word. `cells` is `bsR fr ff Lf 0`, the bytes of `from`; `p1Out` is row 1059's spec, now in Lean.

| name | says |
|---|---|
| `p1_safe_iff` | no state of the run faults if and only if `p1Out cells k = some S1` with |S1| ≤ Lu, for some S1 |
| `p1_runs` | then the run returns `user_args`, leaves `from` alone, and `user_args` holds S1 with its last byte made a NUL, and behind it what was there |
| `p1_fault_is_behind` | every state of the run that faults is a refused load of the FIRST cell behind one of the two buffers |
| `p1_exact_iff` | where `from` holds exactly its k arguments: the run is safe if and only if no argument ends in an unescaped backslash (`NoBug`, row 704) and the right text S fits |
| `p1_right_iff` | whatever lies behind the k arguments: the run returns with the RIGHT text in `user_args` if and only if `NoBug` and S fits |

Three things differ from the statement that row 1059 priced, each by the read: `from` need not end in a NUL (one door more, block 5); nothing is asked of `size`, which the loop never looks at (row 704's theorem wants |S| ≤ size ≤ Lu); and `p1_right_iff` is new (the measured
SX4, with its reason: at the first hit the loop writes a NUL in the cell where the right text has the backslash).

## The objects
1. `Brownfield/SudoP1Spec.lean`, lists only: `p1Out`; its six equations; an argument that does not hit the bug and one that does; `join_clean` (no hit: `p1Out` is `joinS`), `exact_none` (a hit and only k NULs: `none`), `wrong_text`.
2. `Brownfield/SudoP1Exact.lean`: the loop as steps "from the next block to this one" for any post, their bounds about the cells and not about `size`; the refused load beside another region, left and right; four doors (blocks 3, 5, 9, 10); `faultise`; two inductions over
   the cells of `from`, one for the runs that return and one for those that fault; the five claims; closed instances.
3. `attempts/SudoP1ExactRed.lean`, and `attempts/SudoP1SpecCheck.lean`: the Lean `p1Out` against the tool's `p1out` on every string over {NUL, a, backslash, space} of length 0 to 5 and every k from 0 to 3.

## Predictions
| id | prediction |
|---|---|
| XP1 | SudoP1Spec.lean is green within 3 builds and SudoP1Exact.lean within 5; all the row within 10. Each printed name on propext, Classical.choice and Quot.sound at most. |
| XP2 | `faultise` takes every step and every door that it is given, with no twin beyond those of TripleF.lean but the two refused-load lemmas, which are proved by hand and used by name. |
| XP3 | No existing file is edited, no heartbeat limit is raised, and row 704's theorem is an instance of `p1_runs` with one premise less. |
| XP4 | RefuteUnescD6's two inputs are instances of `p1_exact_iff` or `p1_safe_iff`, on the same stores: V1 (`\` NUL `x` NUL, 4 cells) and V2 (with `AAAA` NUL behind it, 4 cells) fault. |
| XP5 | A closed run that returns a WRONG text: V2's bytes with 10 cells. It returns with 0, 120, 32, 65, 65, 65, 65, 0 where the right text is 92, 32, 120, 0. |
| XP6 | The Lean spec and the tool's agree on all 5,460 cases of SudoP1SpecCheck.lean (1,365 strings, four values of k), and one wrong row put into the table is refused. |
| XP7 (it can fail) | Five reds, each refused with one error of its own: |S1| < Lu for ≤; an escaped NUL that ends its argument; the door of block 9 at the last cell of `user_args`; `p1_exact_iff` at V2, where bytes lie behind the arguments; a safe run claimed of V1. |

## What would show it wrong
A block that does something else at a NUL behind a backslash, at `from`'s last cell or at a text that just fits. T's interpreter was asked on 82,839 + 19,871 cases and does not.

*bf-1402: SudoP1Spec.lean and SudoP1Exact.lean are green at the first build, the two in one; every printed name on the three axioms.*

## Addendum 1 (after bf-1402; before the two files of `attempts/` are built)
- `attempts/SudoP1SpecCheck.lean`, by `tools/mk_sudo_p1_spec_check.py`, bf-1403: `saltbuild EXIT=0`; the comparison also refuses the table with one row changed, at each of four places.
- `attempts/SudoP1ExactRed.lean`, bf-1404: `saltbuild EXIT=1` with exactly 5 errors. XR1 (|S1| < Lu), line 16, a type mismatch. XR2 (the escaped NUL ends its argument), line 20, a type mismatch. XR3 (the door of block 9 at the last cell), line 25, `omega` cannot prove it.
  XR4 (`p1_exact_iff` at V2), line 31, "`decide` proved that the proposition … is false" (4 = 9). XR5 (a safe run of V1), line 36, the same of `none = some []`.

*bf-1403 green. bf-1404: 5 errors at the 5 lines pinned, but XR2's is not the kind pinned: "Expected type must not contain metavariables", about its `by decide`, and nothing about the claim. So XR2 has not been refused for what it says.*

## Addendum 2 (before the build)
`attempts/SudoP1ExactRed2.lean`, bf-1405: `saltbuild EXIT=1` with exactly 2 errors. XR2a (the same claim, the byte named), line 11, a type mismatch. XR2b (the same spec at `\` NUL `x` NUL, k = 2), line 15, "`decide` proved that the proposition … is false".
