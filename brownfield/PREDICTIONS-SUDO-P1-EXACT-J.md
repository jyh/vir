# PREDICTIONS-SUDO-P1-EXACT-J: the same domain over the term that is compiled, and what its x86 code returns there (rows 1063 and 1064)

Written 2026-12-21 by the 320th vir head, on local branch `brownfield-p1dom`, before the tools and before any build of the objects below. Row 1061 (RESULTS-SUDO-P1-EXACT) is over T's plain `--movechk` term. The x86 theorem of sudo 1.9.5p1's loop is over T's HARDENED term
(`--cap-var --poison-join --movechk-formed`, TL_unesc_packed_mcvj), and its domain is row 704's: no argument ends in an unescaped backslash.

## The price (row 1063)
**Where the old domain enters the chain:** in one theorem, `UPJ.unesc_packed_p1_cvj_value`. Three theorems use it (`upj_noFaultPV`, `upj_value_typed`, `upj_typed_halts`) and hand its premises on. The proof that every number is in range (`unesc_p1_cvj_srcInRange`, SrcUpj.lean) never
had `NoBug`: its header says that the bug's path advances both places as every other path does. So a wider value theorem goes through to x86 by a change of premises, with no new idea and no block run again there.

| part | builds | from what |
|---|---|---|
| the five claims over the hardened term | 1–2 | SudoP1Exact.lean by script; one premise more, that the cells of `from` are bytes (`hbyte`, as in row 745); the rule of the poison heads has its fault twin (`letIteT_ruleF`) |
| x86: no fault, the value, the memory, and that it returns | 1–2 | TransferUpj, X86Upj, X86OutUpj, TotalUpj by script, the premises about `zs` changed into the one about `p1Out` |
| the reds | 1 | |
| **in all** | **3–5** | the stop: 8 |

A closed call of the compiled loop on an input that hits the bug needs a store of its own (the one of X86WitUnj has two cells in `from`): not in this price; row 1065 if the rest holds.

**Yes.** It says of the COMPILED vulnerable loop what no theorem of ours says now: what it writes when the bug is hit and nothing is overrun, that is, a wrong text, cell by cell.

## The objects
1. `Brownfield/SudoP1ExactJ.lean`, by `tools/mk_sudo_p1_exact_j.py` from SudoP1Exact.lean, by renames that are counted. Names `p1j_…` for `p1_…`.
2. `Brownfield/S2B/X86UpjAny.lean`, by `tools/mk_x86_upj_any.py` from the four files above: `p1_x86j_any_value`, `p1_x86j_any_out` and their `_total` forms: for ANY `from` of bytes and any k that is not 0 as a word, where `p1Out` has a text S that fits `user_args`, the compiled code ends with
   `user_args` returned and S in it, its last byte made a NUL, or in a resource exit.
3. `attempts/SudoP1ExactJRed.lean`.

## Predictions
| id | prediction |
|---|---|
| XJ1 | SudoP1ExactJ.lean is green within 2 builds, X86UpjAny.lean within 2; each printed name on propext, Classical.choice and Quot.sound at most. |
| XJ2 | The statements of the claims are row 1061's but for the term's name and `hbyte` (a script compares them). |
| XJ3 | The x86 statements are those of `unesc_p1_x86j_value`, `_out` and their `_total` forms but for the premises about `zs` and `size`, and S for `joinS fr ff 0 zs` (a script compares them). `size` keeps `inRange size` alone. |
| XJ4 | `faultise` takes the same 16, with no rule beyond row 1061's. |
| XJ5 | `unesc_p1_x86j_out`'s domain is inside of the new one: an `example` derives its premises (`join_clean`). |
| XJ6 (it can fail) | Two reds: without `hbyte` a step at block 3 is refused; the x86 theorem at S with one byte dropped is refused. |
| XJ7 | No existing file is edited; no heartbeat limit is raised beyond what the four source files raise themselves. |

## What would show it wrong
A cell of `from` that is no byte: then the hardened term's poison arm faults where the plain one goes on, so `hbyte` cannot be dropped for it.

*bf-1407: SudoP1ExactJ.lean (10 s) and X86UpjAny.lean (1.9 s) are green at the first build, the two in one; every printed name on the three axioms.*

## Addendum 1 (after bf-1407; before the red file is built)
`attempts/SudoP1ExactJRed.lean`, bf-1408: `saltbuild EXIT=1` with exactly 2 errors. XJR1 (block 3 with nothing known of the cells), line 17, `refine ite_cases` does not fit: the goal is the poison head's `letE`, no `ite`. XJR2 (the text with its first byte dropped), line 26, a type mismatch.

*bf-1408: 2 errors, at 17 and 26, as pinned.*

## Addendum 2 (row 1065; before its builds): the compiled loop called on an input that hits the bug
`Brownfield/S2B/ClosedBug.lean`, by `tools/mk_closed_bug.py` from ClosedPacked.lean (row 1042's store, layout and machine) with two bytes changed: `from` is backslash, NUL, `a`, NUL and 12 times `x`; k = 1; `user_args` is 4 zero cells. The code facts are X86WitUnj.lean's as they stand.

| id | prediction |
|---|---|
| XB1 | Green within 2 builds. `p1_bug_at`: `p1_x86j_any_out_reaches` at closed terms, no premise left; `p1_bug_cells`: the first three cells of `user_args` are 0, 97, 0; `bugB`: the argument hits the bug, so no theorem before row 1064 speaks of this input. |
| XB2 (it can fail) | `attempts/ClosedBugRed.lean`: exactly 2 errors, "`decide` proved that the proposition … is false": the right text's 92 in the first cell (line 13), and `NoBug` of this input (line 17). |
