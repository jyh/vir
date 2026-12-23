# RESULTS-SUDO-OWN-FIT: ONE closed call of the packed loop cut out of sudo 1.9.5p1 (CVE-2021-3156), the one argument `\` with two NULs behind its own in a `user_args` of two cells, the size that sudo's caller computes: the argument is hit, and the program compiled without bounds checks and the one compiled with them both return normally, leave NUL and NUL in the buffer where the right text is `\` and NUL, and leave the cells behind it as they were (one cell in `p1_own_fit_pair`; 2^20 cells in `p1_own_fit_wide`, Addendum 2) (row 1129)

Scored 2026-12-22 by the 350th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-OWN-FIT (9fd79dd3: pinned before the first build of the new Lean file and before the first run of its reds). Two Lean runs, bf-1518 and bf-1519.
The loop is that of sudo 1.9.5p1, public and repaired since January 2021, cut out of `set_cmnd`; nothing here goes beyond the loop and its two buffers.

**In one sentence** (`p1_own_fit_pair`, `Brownfield/S2B/SudoOwnFit.lean`): on the one machine `cpuF`, whose `from` holds `\` NUL NUL NUL and whose `user_args` has two cells, with one argument asked for, the program that the compiler makes of the loop without checks and the program that it makes of the same source with checks each come back to the caller with the status of a normal return and the answer 1, the two cells of the buffer hold NUL and NUL, and the cell behind the buffer holds the pattern that it held before the call.

It is ONE call, of the Lean model of the processor; no machine code was run. *(So at the score. Since row 1130 both images have run it: Addendum 1.)* It is the third of the three outcomes that row 1124's count has for a call at the caller's own size in which an argument is hit:

| the outcome, by row 1124's count | a closed call on the machine | without checks | with checks |
|---|---|---|---|
| one pass has no text (the loop reads behind `from`) | `cve_2021_3156_pair` | see `RESULTS-SUDO-HARM.md` | see there |
| a text that is too long | `p1_closed_short_pair`, the machine `cpuT`: `\` NUL `a` NUL in two cells | a normal return, a NUL written BEHIND the buffer | FAULT, that cell as it was |
| a text that fits | `p1_own_fit_pair`, the machine `cpuF`: `\` NUL NUL NUL in two cells | a normal return, the cells behind the buffer as they were (one stated at the score, 2^20 since row 1134: Addendum 2) | the same |

`cpuT` and `cpuF` differ in ONE cell of `from`: the byte behind the argument's NUL, `a` there and NUL here. That byte is not the argument's, and it is not the caller's to choose.

## The call
The one argument is `\`, a lone backslash: it is hit (`hitsBug [92] = true`). Packed it is `\` NUL, and sudo's caller computes two cells for it. The right text is `\` and NUL (`own_fit_input`). The loop takes the backslash for an escape of the NUL behind it, copies that NUL, goes on behind the argument, meets the next NUL at once and ends the argument there with a blank; the last byte is then made a NUL. One pass has the text NUL, blank: two bytes (`textF`), and they fit.

| | the status | the buffer's two cells | the cell behind them |
|---|---|---|---|
| before the call | 0xA5A5A5A5A5A5A5A5 | 0x77, 0x77 | 0x77 |
| without checks | 0, a normal return | NUL, NUL | 0x77 |
| with checks | 0, a normal return | NUL, NUL | 0x77 |
| the right text | | `\`, NUL | |

The first three rows of cells are stated by `p1_own_fit_pair`, the row "before the call" too, and the fourth by `own_fit_input` *(mended by row 1134: it said "all four")*; the answer is 1 in both runs. "Back" is not stopped, at the caller's address 0x500000, the stack pointer above the return address.

## How
- The unchecked half is `p1u_ran` (`Brownfield/S2B/SudoShort.lean`) at these cells: it has no premise on the fit. The checked half is the first arm of `p1c_ran` (`Brownfield/S2B/RanUc.lean`), "one pass has a text that fits"; its second arm is refuted by `textF`.
- `p1c_ran_args` and `p1c_ran_args_full` were read first, as the row ordered. They do not give the checked half: where an argument is hit they end in "FAULT, or a normal return with a NUL for the backslash" and do not say which. Here it is the second, and `p1c_ran` says so.
- No theorem of the compiler is touched, and no Lean file that was there is edited.

## Three sentences shown FALSE, and the reds are those three
By `back_unique` with `PRs_none` and `PRc_none` (`Brownfield/S2B/SudoShortOnly.lean`), as they are: the machine is back at 0x500000 at one number of steps at most.

| the sentence | false by |
|---|---|
| without checks: back, and the cell behind the buffer holds a NUL | `own_fit_cell_false` |
| with checks: back, with the status FAULT | `own_fit_fault_false` |
| with checks: back, and the first cell of the buffer holds the backslash, as the right text has it | `own_fit_right_false` |

`attempts/SudoOwnFitReds.lean` tries to prove these three, each in a namespace of its own, and `tools/sudo_own_fit_pin_check.py` compares each with what its green theorem denies, token for token. What a red shows is that one proof term fails; that NO proof exists is what the green theorem says. All three are about this one closed call.

## Scores
| id | verdict | measured |
|---|---|---|
| OF1 | a record | asked before the pin: the two older theorems read; `tools/sudo_own_fit_pin_check.py`, exit 0; `tools/open_census.py`, 0 findings; the imports' build outputs by mtime |
| OF2 | **HOLDS** | bf-1518 `saltbuild EXIT=0`, no error, the first build of the file; 8.4 seconds for `SudoOwnFit.lean`, 1,067 jobs, the others replayed |
| OF3 | **HOLDS** | the same build; `p1u_ran` and `p1c_ran` as they are, no lemma added |
| OF4 | **HOLDS** | the same build; `back_unique`, `PRs_none` and `PRc_none` as they are |
| OF5 | **HOLDS** | bf-1519 `saltbuild EXIT=1`, three errors, at lines 17, 28 and 39, each at column 22, one in each mutant, none a timeout; all three "Application type mismatch", each at the one conjunct that the mutant changed (= 119 for = 0; = 0 for = 1; = 0 for = 92) |
| OF6 | **HOLDS** | ONE build for the file (three were allowed). Seven own axiom lines: `own_fit_input` on no axiom, `textF` on propext, `calledF` on propext and Quot.sound, the other four on propext, Classical.choice and Quot.sound. No heartbeat limit and no `sorry` in the file |
| OF7 | **HOLDS** | the Lean file, the file of the reds, the script and the two pages are new; after both runs no tracked file differs from the pin |

2 to 3 Lean runs for the green and one for the reds were pinned. It took 1 and 1. The pin had said that a first build red by a slip of proof text was likely; there was none. A first build that is green proves nothing that a later one would not; it is said because the price was pinned.

## What it is not
- **Not a sentence for every input.** One closed call. When a hit at the caller's own size has a text that fits is row 1124's sentence, counted there on generated cases and on the test's inputs, and not proved.
- **Not "a hit at the caller's size is harmless".** On `cpuT` the same argument in the same two cells writes behind the buffer. And here the buffer does not hold the right text: the caller gets an empty string where the argument was a backslash (`own_fit_right_false`), with a normal return from both programs.
- **Not "bounds checks are of no use".** For every input that `p1c_ran` covers (a `from` of 1 to 2^20 bytes, k not 0, a buffer of 1 to 2^20 cells) the `M` cells behind the buffer, for any `M` up to 2^20, are as they were after the checked run *(mended by row 1134: it said "the cells behind the buffer")*; here each of the 2^20 cells behind it holds what it held (`p1_own_fit_wide`). What a normal return of the checked program does not say is that the text is right.
- **Not of sudo's own memory.** Where `from` and `user_args` lie there, what stands behind the arguments, and the whole of `set_cmnd` are not the loop's to say. The machine has `from` in front of `user_args`, at the addresses of `s4/`.
- **Not a run of machine code.** This call is not one of the 1,003 inputs of `s4/sudo_test.py`, and no image has run it. *(So at the score. Since row 1130 `s4/sudo_short.py` runs it on both images beside the inputs: Addendum 1.)* The line-by-line model of the C loop in that script agrees (`tools/sudo_own_fit_pin_check.py`, part 3: the cells 0 and 1 written with NUL and NUL, no access outside the two buffers), and that is a model in Python, no proof and no machine.
- **Not of a machine that is STOPPED** at the caller's address, which is no return, or of a caller whose address lies inside the program.
- The number `size` that is compiled into both programs is 2, the cells of `user_args`; the vulnerable loop does not use it.

## Addendum 1 (2026-12-22): the call on both images (row 1130)
`s4/sudo_short.py` runs this call beside the test's inputs since row 1130 (pinned before the run; `logs/sudo1130-short-001.log`): on `s4/image/sudo-orig` and on `s4/image/sudo-origchk` a normal return with the answer 1, 0, the two cells of the buffer written with NUL and NUL, and no other cell of the 512 in front, of the cells behind up to the end of the page, or of `from` changed. Each of the two runs with the cell behind the buffer written, and each rewritten as FAULT, is refused by the judgement (0 of 4 accepted). So the sentence "no machine code was run" was true at the score and is not true now.
Its limits are that script's: Rosetta 2, not an x86-64 processor; a test of what the theorem SAYS against the bytes of two images, and no proof; that the images hold the programs of the theorem is the subject of older pages.

## Addendum 2 (2026-12-22): the non-author read of rows 1129 and 1130, by another model, and what was done for it (rows 1131 and 1134)
Its verdict: CONCUR, 0 HIGH, 1 MEDIUM, 3 LOW, 5 NOTE; no false and no vacuous theorem. By a reader on another model than the author's, read only: no build, no image, no script of this tree run; two scripts of its own. Every finding is taken. Pinned before the build and the runs: PREDICTIONS-SUDO-OWN-FIT-WIDE (752bea26).

**MEDIUM: "nothing behind the buffer" was said where ONE cell behind it was stated.** The title, the third row of the table of three outcomes and one "Not" sentence of this page said it of the region, and two comments of `SudoOwnFit.lean` said as much; `p1_own_fit_pair` calls `p1u_ran` and `p1c_ran` with M = 1. Mended by stating more, and by saying what is stated:
- `p1_own_fit_wide` (`Brownfield/S2B/SudoOwnFitWide.lean`): on `cpuF`, without checks and with them, the machine is back and every cell i of the buffer's region with 2 ≤ i < 2 + 2^20 reads what it read before the call. It is the two general theorems as they are at M = 2^20, the largest M that they take; `p1_own_fit_wide_last` uses the range at its far end, cell 1048577.
- The four sentences are mended in place and marked. The two comments are changed (no statement, no proof): the header's "no access leaves a buffer" is now given as the word of the pin check's line-by-line model, since no theorem here states the accesses of this run.
- **What is still not said:** that NOTHING is written behind the buffer. A cell further behind than 2^20 cells is not named, and a cell written with what it held reads as it was. The pin of row 1129 keeps its own sentence ("they stop every write behind the buffer ... and here there is none to stop") as it was sealed; it says more than is proved.

| id | prediction | outcome |
|---|---|---|
| WF2 | three theorems: `calledF_input`, `p1_own_fit_wide`, `p1_own_fit_wide_last` | **HOLDS**, the statements as pinned. |
| WF3 | green in at most three builds; three own axiom lines on the three; no new lemma; the seven lines of `SudoOwnFit.lean` as in bf-1518 | **HOLDS.** bf-1523, the FIRST build: `saltbuild EXIT=0`, 0 errors; lines 46 to 48 of the new file: `calledF_input` on `[propext, Quot.sound]`, the other two on `[propext, Classical.choice, Quot.sound]`; the seven lines of `SudoOwnFit.lean` equal those of bf-1518 by `diff`. |
| WF4 | the red: `EXIT=1`, one error at line 18, column 198 or 201 | **HOLDS**, at 201. bf-1524: one error, at `attempts/SudoOwnFitWideMut.lean:18:201`, where `decide` proved `2 ^ 20 + 1 ≤ 2 ^ 20` false; `saltbuild COUNTS err=1`. |
| WF5 | the tool exits 0; the old five mutants line for line; the sixth accepts exactly two kinds, each every run | **HOLDS.** `logs/controls1134-mutants-001.log`: its first eleven lines equal those of `logs/controls1130-mutants-001.log` by `diff`; the sixth: "the same, the answer one less, the room 191 of 191; off the bug, the answer one more, both programs 10560 of 10560". See RESULTS-CARES-OWN, Addendum 5. |
| WF6 | no statement and no proof of an old Lean file changed; the two image tests not edited | **HOLDS.** |

**LOW 1:** "All four rows of cells are stated by `p1_own_fit_pair`": the fourth row, the right text, is `own_fit_input`'s fourth conjunct. Mended in place.
**LOW 2: the input and the machine met in a shared literal only.** `calledF_input : Called (packed [[92]] ++ [0, 0]) (packed [[92]]).length 0x500000 cpuF` is the one closed line that ties them: the machine `cpuF` is called on the packed argument with two NULs behind it, at the size that sudo's caller computes.
**LOW 3** is about row 1130's mutant tool: RESULTS-CARES-OWN, Addendum 5.
**NOTE 1:** in the table of three outcomes, the row "one pass has no text" stands on no theorem's STATEMENT: that one pass over `\` NUL `a` NUL with two arguments has no text is a step inside the proof of `p1c_closed_behind` (`SudoHarm.lean`; the reader's finding, which I did not check again), and "the caller's own size" is said in prose only. The reader recomputed both (the packed list has four cells, the pass has no text). It is so; no theorem says it.
**NOTE 2** is the "Not" sentence about `p1c_ran`, mended above. It also leaves out premises that "that `p1c_ran` covers" carries: bytes below 256, `size` and k in the signed range, the machine as `Called`, a canonical return address.
**NOTE 4 (Addendum 1 of this page):** the closed call's "0 of 4" changed runs accepted is 0 by the text of the judgement once its first clause holds (each change hits a cell or the verdict that the judgement reads): a reading of the script, not a test that could have come out otherwise.
NOTEs 3 and 5 are of the c-ares pages: RESULTS-CARES-OWN, Addendum 5.
