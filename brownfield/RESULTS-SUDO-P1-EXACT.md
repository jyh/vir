# RESULTS-SUDO-P1-EXACT: exactly where the loop of CVE-2021-3156 is safe, as a theorem (row 1061)

Scored 2026-12-21 by the 320th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P1-EXACT (8521efab; Addenda 1 and 2 before their builds). Four builds: bf-1402 green, both files at the first build; bf-1403 green, the check of the spec; bf-1404 and
bf-1405 the reds. The function is sudo 1.9.5p1's loop, public and fixed since January 2021; nothing here goes beyond the function and its two buffers.

**In one sentence** (`p1_exact_iff`): with exactly its k arguments in `from`, k ≥ 1, no state of the run of T's term faults if and only if no argument ends in an unescaped backslash and the right text fits `user_args`.

## The theorems (`Brownfield/SudoP1Exact.lean`)
`from` is any Lf cells and `user_args` any Lu cells, in any well-formed store that holds the two and nothing else (a well-formed store has no empty region, so Lf and Lu are at least 1); `k` is any number that is not 0 as a 64-bit word, and `size` is any number, since the loop never looks at it. `p1Out` is one pass over the bytes of `from`
(`Brownfield/SudoP1Spec.lean`): the text that the loop writes, or `none` where it reads behind them.

| name | what it says |
|---|---|
| `p1_safe_iff` | for ANY `from`: no state of the run faults if and only if `p1Out` has a text, and it is no longer than Lu |
| `p1_runs` | then the run returns `user_args`, `from` is as it was, and `user_args` holds that text with its last byte made a NUL |
| `p1_fault_is_behind` | every state of the run that faults is a refused load of the first cell behind `from` or of the first cell behind `user_args` |
| `p1_exact_iff` | where `from` holds exactly its k arguments: safe if and only if `NoBug` (no argument ends in an unescaped backslash, row 704) and the right text fits |
| `p1_right_iff` | whatever lies behind the k arguments: the run returns with the RIGHT text in `user_args` if and only if `NoBug` and that text fits. "In `user_args`" is all Lu cells here, those behind the text as they were; `p1_right_cells_iff` (below) asks for the text's cells alone |
| `p1_value` | row 704's value theorem with one premise less: it asked for \|S\| ≤ size ≤ Lu, this one for \|S\| ≤ Lu |
| `p1_V1`, `p1_V2` | `\` NUL `x` NUL faults; with `AAAA` NUL behind it and four cells it faults too. The stores are RefuteUnescD6's; no premise is left |
| `p1_V2_wrong` | with ten cells the same input returns, and `user_args` holds NUL `x` space `AAAA` NUL, where the right text is backslash, space, `x`, NUL |

**Why, in the lists' three lemmas.** A hit copies the NUL that ends the argument and passes over it, and the loop still asks for as many arguments as before (`arg_hit`). So with only k NULs in `from` it runs out of them (`exact_none`). With more bytes behind, as in sudo itself, it can
go on; but it has written a NUL in the very cell where the right text has the backslash, and both texts go on behind that cell, so no size and no bytes behind the arguments make them equal (`wrong_text`).

## Scores
| id | verdict | measured |
|---|---|---|
| XP1 | **HOLDS** | both files at bf-1402, the first build of either; four builds in all, for the 6 to 11 of the price; the nine names of SudoP1Exact.lean on propext, Classical.choice, Quot.sound |
| XP2 | **HOLDS** | `faultise` took 12 steps and 4 doors of 16; by hand and used by name: `load_outLF`, `load_outRF` |
| XP3 | **HOLDS** | between the pin and bf-1405 no file that was there before is changed (`git diff --diff-filter=MDR`) but the pin's own page, by its addenda; no heartbeat limit raised; `p1_value` |
| XP4 | **HOLDS** | `p1_V1`, `p1_V2`, by `p1_safe_iff` |
| XP5 | **HOLDS** | `p1_V2_wrong`; the right text by `decide` beside it |
| XP6 | **HOLDS** | bf-1403: 5,460 results of 5,460; the table with one row changed is refused, at each of four rows |
| XP7 | **PART** | bf-1404 gave five errors at the five lines pinned. Four are of the kind pinned. XR2's was about a metavariable in its own `by decide`, so it said nothing of the claim. It was put again, in two forms, and refused for what it says (bf-1405) |

**A miss in the second pin:** Addendum 2 says lines 11 and 15; the errors are at 10 and 14. The numbers were typed before the file was asked. The kinds are as pinned.

**No block of row 704 was used again as it stood.** Its lemmas have their post fixed and speak of `size`. Here each block is one step for any post, with its bound about the cells; the texts are row 704's. Then one induction over the cells of `from` gives the runs that return, one
more over the same steps, read by `faultise` as steps of a run that faults, gives the others. New by hand: the load that is refused beside another region, on either side. Neither command names the program, so a second function with two buffers starts from there.

## What it is not
- **T's term, not the C.** T, the translator, is tested and not proved. The spec was compared with the native C on 72,929 inputs and with the term on 82,839 (RESULTS-SUDO-P1-DOMAIN), and by another head on 114,991 and 19,871 more: 0 differ.
- Behind `user_args` the refused load is T's probe for `to++`. The C has no read there: it writes in that cell.
- The packed form of the loop (its k arguments in one block of memory), not sudo; and nothing about what an overrun can be used for.
- k = 0, where the loop writes in front of `user_args`. sudo's caller does not pass it (NewArgc > 1: PREDICTIONS-SUDO-D6-SAFE).
- The source's term only. No x86 statement is made for this one; row 704's has one for its own domain (RESULTS-SUDO-P1-ITEM5-X86). *(The same claims for the two terms that are compiled, and their x86 code: RESULTS-SUDO-P1-EXACT-UP, the plain one, and RESULTS-SUDO-P1-EXACT-J, the hardened one.)*
- *Read by another head the same day (row 1062). The statements say what this page says of them, and the four refused loads are the only places where the term faults: blocks 3 and 5 are the C's own reads, blocks 9 and 10 are T's probe of the cell that the C writes next.
  What that read added is in `attempts/Read1062Probe.lean` (bf-1411 green, the first build; three reds, bf-1412):* `p1_right_cells_iff`, *the right text by its own cells, whatever is behind them;* `text_cases`, *that a text of the loop always means that `from` holds its k arguments, so
  that the right text is defined;* `p1_safe_iff_frame`, *the exact domain in a store that holds more than the two buffers;* `wf_both`, *no empty buffer; and closed instances of* `p1_exact_iff` *and* `p1_right_cells_iff` *(*`exact_V1`, `exact_V3`, `right_V2`*), of which the first had none.*
