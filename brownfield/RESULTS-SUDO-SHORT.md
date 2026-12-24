# RESULTS-SUDO-SHORT: a `user_args` of one cell at least that is too short, for every input of at most 2^20 bytes for which one pass has a text: the packed loop cut out of sudo 1.9.5p1 (CVE-2021-3156), compiled WITHOUT bounds checks, returns as if all were well and writes the rest of the text into the caller's cells behind the buffer; compiled with checks it ends in FAULT and those cells are as they were (row 1113; part 4 of PRICE-OVERFLOW.md)

Scored 2026-12-22 by the 348th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-SHORT (a35f665c: pinned before the first build of the two new Lean files, before the first run of the reds, and before the first run of the script on a machine). Two Lean runs, bf-1515 and bf-1516.
The loop is that of sudo 1.9.5p1, public and repaired since January 2021, cut out of `set_cmnd`; nothing here goes beyond the loop and its two buffers.

**In one sentence** (`p1_overflow_pair`, `Brownfield/S2B/SudoShort.lean`): on every machine that calls the loop as `s4/` calls it, with a `from` of at most 2^20 bytes, a `size` and a k of the signed 64-bit range, k not 0, for which one pass over `from` has a text S, and with a `user_args` of Lu cells, one at least, where S has more than Lu bytes: the program that the compiler makes without checks comes back with the status of a normal return, and the bytes of S from the number Lu on, the last made a NUL, stand in the cells behind the buffer; the program that it makes of the same source with checks comes back with the status FAULT, and those cells are as they were.

**All that the unchecked loop leaves** (`p1u_ran`): for the same inputs and ANY `user_args` of 1 to 2^20 cells, with no premise that the text fits or that it does not: back at the caller (not stopped, at its address, the stack pointer above the return address), the status of a normal return, the answer 1, 0; S with its last byte made a NUL stands in the cells from the buffer's start on; and these are as they were: the cells from the text's end to M cells behind the end of the buffer or of the text, whichever is further, any M from 1 to 2^20; the 512 cells in front of the buffer; and `from`. S is the specification's `p1Out`, what the VULNERABLE loop writes, the right text or not. Both theorems also ask that every byte of `from` is below 256, that the table of instruction lengths goes from 1 to 15 (the programs are those of any such table), and that the return address is canonical.

Until now the unchecked loop's theorem for every input was said where the text fits its buffer (`p1_x86_any_out_reaches`, `RESULTS-SUDO-P1-EXACT-UP.md`), and the overflow itself for closed calls (`RESULTS-SUDO-HARM.md`). This is the overflow for every input that has a text. It is the twin of `RESULTS-CARES-SHORT.md`, for the second program.

## How
- **A text is no longer than the cells it was read from** (`p1Out_le`), so a store whose buffer has room for the whole text stays below 2^20 cells.
- **In the source's stores** (`p1u_short`): the older theorem of the unchecked loop on a store whose buffer has Lq cells, enough for the text, carried by `compile_x86_short` (`Brownfield/S2B/ShortCall.lean`) to a machine whose call says Ls, any number. `up_blind` and `up_blind_main` (`Brownfield/S2B/LenSigs.lean`, checks that the kernel runs on the lowered code) are that theorem's premise for this loop: of its four arguments, the two lengths may differ between the two calls. *(Row 1130: what a yes of those two checks means for a run is `blind_x86`, `Brownfield/LenBlind.lean`, which `compile_x86_short` takes as its premise.)*
- **In raw cells** (`p1u_ran`): that, at the addresses of `s4/`, with the store's buffer as long as the longer of the two has to be.
- **The pair** (`p1_overflow_pair`): `p1u_ran` and the older `p1c_ran` of the checked loop, whose second end it is where no text fits.
- No theorem of the compiler is touched, and no Lean file that was there is edited.

## The closed calls
`\` NUL `a` NUL with one argument asked for; one pass has the text NUL, `a` and a blank, three bytes.

In TWO cells (`cpuT`), the `size` that sudo's caller computes for the one argument `\`: its byte and its NUL (`p1u_closed_short`, `p1_closed_short_pair`):

| | the status | the buffer's two cells | the cell behind them | the next |
|---|---|---|---|---|
| before the call | 0xA5A5A5A5A5A5A5A5 | 0x77, 0x77 | 0x77 | 0x77 |
| without checks | 0, a normal return | NUL, `a` | **NUL** | 0x77 |
| with checks | 1, FAULT | not said | **0x77** | not said |

In FOUR cells (`cpu0`), where the text fits (`p1_closed_fit_pair`, `Brownfield/S2B/SudoShortOnly.lean`; the number `size` that is compiled into the loop is still 2 there, as in the older `p1_ran_closed`, a call that the test's runner never makes): both programs come back with the status 0, and the fourth cell, behind the text, holds 0x77 still.

Of the rows "before the call" the theorems state the status cell and the cell behind the buffer (`cpuT`) and the fourth cell (`cpu0`); the other cells hold 0x77 by the machines' definitions. On `cpu0` the status cell holds no pattern: it reads 0 before the call, so its 0 after does not show a write there; `cpuT` has the pattern.

## Five sentences shown FALSE, and the reds are those five
`PRs_none` and `PRc_none`: neither compiled loop has an instruction at an address below 0x200000000000, for any `size` and k and any table of instruction lengths of at most 15. 0x500000, the return address of the closed machines `cpuT` and `cpu0`, is below it, so by `back_unique` (`Brownfield/S2B/CaresOwnOnly.lean`) the machine is back there at one number of steps at most, and a sentence "there is a number of steps at which it is back and the cell holds X" can be shown false.

| the sentence | false by | on what |
|---|---|---|
| a text is SHORTER than the cells it was read from | `text_lt_false` | no argument asked for, no cells: the empty text |
| two cells, without checks: back, and the cell behind the buffer holds 0x77 still | `short_kept_false` | `p1_closed_short_pair`, `back_unique` |
| two cells, with checks: back, with the status of a normal return | `short_chk_ok_false` | the same |
| four cells, without checks: back, and the fourth cell holds a NUL | `fit_cell_false` | `p1_closed_fit_pair`, `back_unique` |
| four cells, with checks: back, with the status FAULT | `fit_fault_false` | the same |

`attempts/SudoShortReds.lean` tries to prove these five, each in a namespace of its own, and `tools/sudo_short_pin_check.py` compares each with what its green theorem denies, token for token. What a red shows is still that one proof term fails; that NO proof exists is what the green theorem says. The first sentence is false at k = 0, which the theorems of the machine leave out; it is the weakest of the five. The last four are about two closed calls; no sentence "for every input" of the machine is shown false.

## Against the image's bytes
`s4/sudo_short.py` (`logs/sudo1113-short-001.log`, its first run on a machine) runs the 1,003 inputs of `s4/sudo_test.py`, in a runner whose `user_args` holds a pattern that is no byte. 858 are covered (`size` at least 1, k not 0, a text); on 296 of them the text does not fit, by 1,897 bytes in all and 26 at most on one call, and 153 of the 296 are calls with the `size` that sudo's caller computes, each with the bug. `s4/image/sudo-orig` ends on 858 of 858 as `p1u_ran` says, the 296 among them; `sudo-origchk` ends on 296 of the 296 in FAULT with no cell at or behind the buffer's end changed; of the 153, 153 and 153. The three controls of the first judgement (the text cut at `size`; one cell more; the last byte not made a NUL) pass on 0 of 296, 0 of 858 and 0 of 858; the two of the second (the checked run said to return normally; the unchecked run said to change no cell at or behind the buffer's end) on 0 of 296 each. The closed call in two cells, run beside them: as the theorem says. That is a test of the theorems' words against the bytes of two images, and no proof. Its limits: Rosetta 2, not an x86-64 processor, and the log itself carries no date, commit, image hash or platform, so that and "first run" are the author's word; texts of at most 35 bytes; the cells around are the 512 in front and those up to the end of the buffer's page; a write of the value that was there does not show; every run has the loop's `size` equal to the cells of `user_args`, which the theorems leave independent; the judgement is stricter than `p1u_ran` in two things (the runner's count of answer words, and every cell of the arguments' page, not `from` alone); and the five controls are 0 by logic once the two lines above them are full: they read the judgement's text (Addendum 1).

## Scores
| id | verdict | measured |
|---|---|---|
| SS1 | a record | asked before the pin: the script's count without a machine; `tools/sudo_short_pin_check.py`, exit 0; `tools/open_census.py`, 0 findings |
| SS2 | **HOLDS** | bf-1515 `saltbuild EXIT=0`, no error, the first build of both files; 8.4 seconds for `SudoShort.lean` |
| SS3 | **HOLDS** | the same build; `p1u_ran` as drafted by the 342nd head, no premise added |
| SS4 | **HOLDS** | the same build |
| SS5 | **HOLDS** | the same build |
| SS6 | **HOLDS** | the same build; 1.6 seconds for `SudoShortOnly.lean`; `back_unique` used as it is |
| SS7 | **HOLDS** | `logs/sudo1113-short-001.log`, the first run, `SUDO-SHORT-END ok` |
| SS8 | **HOLDS** | bf-1516 `saltbuild EXIT=1`, five errors, at lines 18, 29, 40, 52 and 64, one in each mutant, none a timeout. R1: "Type mismatch" (`≤` for `<`). R2 to R5: "Application type mismatch", each at the one conjunct that the mutant changed |
| SS9 | **HOLDS** | ONE build for the two files (three were allowed). Fourteen axiom lines: `text_lt_false` on no axiom, `p1Out_le` on propext and Quot.sound, the other twelve on propext, Classical.choice and Quot.sound. No heartbeat limit and no `sorry` in either file |
| SS10 | **HOLDS** | the two Lean files and the file of the reds are new; after both runs no tracked file differs from the pin |

2 to 3 Lean runs for the green and one for the reds were pinned. It took 1 and 1. The pin had said that a first build red by a slip of proof text was likely; there was none. A first build that is green proves nothing that a later one would not; it is said because the price was pinned.

## What it is not
- **Not an input for which one pass has NO text.** There the loop reads behind `from` (118 of the 1,003 inputs; one closed call of that is `cve_2021_3156_pair`), and the theorems are silent. The 29 inputs with `size` 0 are left out too: the buffer has one cell at least.
- **Not `set_cmnd`.** The loop is cut out of it. What the bytes behind `user_args` fall on in sudo's heap, and what an attacker does with them, is not here; `from` lies in front of the buffer in the call, and where the two lie in sudo's own memory is not said.
- **S is the vulnerable loop's text.** On a call with the bug it is not the arguments joined by blanks; where it goes wrong is the subject of an older page (`RESULTS-SUDO-P1-DOMAIN.md`).
- **"As they were" is said of the cells that the theorem names:** M behind the end, any M to 2^20, the 512 in front, and `from`. Of the program's own stack, environment and work cells, and of the rest of the memory, nothing is said. A cell that held the byte that is written holds it after: "written" is the specification's word, and the closed calls and the test show it on a pattern.
- **Neither half of the pair says what stands in the buffer:** it names the status and the cells from Lu to the text's end. `p1u_ran` says the buffer for the unchecked run, and `p1c_ran_full` (`Brownfield/S2B/RanUcFull.lean`) for the checked one.
- "Comes back", the machine, a cell and the program are what they are in `RESULTS-CARES-SHORT.md`.

## Addendum 1 (2026-12-22): the non-author read of this page and its theorems, and what was done for it (row 1123)
Its verdict: QUERY, 0 HIGH, 3 MEDIUM, 7 LOW. By a fresh reader that ran no Lean. It found no false and no vacuous theorem; it derived SS2 to SS10 again from the logs and the files, the five reds and the fourteen axiom lines among them, and read the pin as 64 seconds older than the start of bf-1515.
- **Its first MEDIUM, corrected in place:** the title and the README's sentence lacked "a `user_args` of one cell at least". 27 of the 1,003 inputs have a text and `size` 0; the text does not fit there, and no theorem covers them. The pin's title and the subject of the commit that closed the row have the shorter words and stand as written.
- **Its second, cured:** the five controls of `s4/sudo_short.py` follow by logic once the script's two first lines are full. Both image tests now hold each judgement against every run with ONE thing changed in it (the first cell behind the buffer not written; one cell more; the verdict rewritten; a cell written at the buffer's end or in front of it; a cell in front or of `from` changed). Pinned before its first run; `logs/sudo1123-short-001.log`: every such control accepted 0 runs, seven kinds on the 858 calls, and the older lines are byte for byte as they were. They show that a judgement REJECTS a run that differs so; they test the script's judgements and are no second measurement of the images.
- **Its third, cured:** the control of `tools/sudo_short_pin_check.py` compared two lists in memory and could not fail. It is a plant now: a copy of the reds text with one token of a statement changed, read again by the same pattern, has to differ.
- **Smaller things, corrected in place:** 0x500000 is the return address of the closed machines, and the test's runner returns into its own code; neither half of the pair says what stands in the buffer; the loop's `size` and the cells are independent in the theorems and equal in every run; the three premises that the page had not named; what the judgement asks beyond `p1u_ran`; what the log does not carry.
- **One statement made stronger:** `p1u_closed_short`, from which the table has the buffer's two cells and the next one, said "at the caller's address" and not "not stopped". It says both now, and the stack pointer, as the pair does. With the comments of five Lean files (the two reads' wordings), one build: bf-1517, `saltbuild EXIT=0` at its first build, no error; the 34 axiom lines of the six files as in bf-1513 and bf-1515 but for their line numbers. The two files of reds were not run again: no statement that a mutant uses has changed.
- What the read could not do: build; look into the x86 package's own definitions of a canonical address and of a stop, which lie outside this repository's history; check that the two images hold the programs of the theorems (older pages are about that).

## Addendum 2 (2026-12-22): the non-author read of row 1123's corrections, by another model, and what was done for it (rows 1126 and 1130)
Its verdict: CONCUR, 0 HIGH, 1 MEDIUM, 3 LOW, 5 NOTE, for both programs; the whole of it is in `RESULTS-CARES-OWN.md`, Addendum 4. Of this page:
- **Its MEDIUM, cured here:** of the five clauses of this script's unchecked judgement, the answer and the answer words had no changed run. Two kinds more: the answer 0 for 1, and the second answer word 1 for 0. Pinned before their first run; `logs/sudo1130-short-001.log`: each accepts 0 of 858, and every line but that of the controls on the data and one new line is byte for byte as it was. `tools/data_controls_mutants.py` (`logs/controls1130-mutants-001.log`): with the answer taken out of the judgement the first accepts every run, with the answer words taken out the second, and no other kind accepts one. With the six that the read had counted so, all eight clauses of this script's two judgements are now each the only refuser of some control.
- **Its third LOW, corrected:** the docstring of `p1u_closed_short` said that the status cell "and the cells of the buffer and behind it" held a pattern before the call. The statement says so of the status cell and of the ONE cell behind the buffer; the other cells hold 0x77 by `cpuT`'s definition, as this page had it. A comment only, the code tokens equal; bf-1520, `saltbuild EXIT=0` at its first build, three files built, their 21 own axiom lines as in bf-1517 and bf-1518, line numbers too. The files of reds were not run again: no statement has changed.
- **Two notes taken:** "How" names `blind_x86` now, where the two checks get their meaning; and the last control's label says which front it means, the cells in front of `from`.
- **A fifth note, answered:** the title and the README's clause do not say "k not 0". With no argument asked for the text is empty, and an empty text fits a buffer of one cell; so "a text that does not fit" has k not 0 in it, and the words stand.
- **Added with it, not asked by the read:** the script runs the closed call of row 1129 beside the inputs (`\` NUL NUL NUL, one argument, two cells: a hit whose text fits; `RESULTS-SUDO-OWN-FIT.md`). Both images return normally with NUL and NUL in the buffer and no other cell changed; each of the two runs with the cell behind the buffer written, and each rewritten as FAULT, is refused.
