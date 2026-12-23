# RESULTS-CARES-OWN: in a buffer of the size that c-ares 1.11.0 itself counts, the name writer cut out of it (CVE-2016-5180), compiled WITHOUT bounds checks, writes exactly ONE cell behind the buffer, with a 0, for every name below 2^20 bytes that the writer accepts and that ends on an escaped dot; the specification's bytes pass that count for no other name (row 1115)

Scored 2026-12-22 by the 342nd vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-OWN (5ad1b4c4). Two Lean runs, bf-1511 and bf-1512.
The writer is that of c-ares 1.11.0, public and repaired since 2016; nothing here goes beyond the function and its two buffers.

**In one sentence** (`wv_own_size`, `Brownfield/S2B/CaresOwn.lean`): on every machine that calls the writer as `s4/` calls it, with a name without a NUL that the writer accepts (no empty label, no label over 63 bytes) and that ends on an escaped '.' (`endsEscL nm`), whose cells, its NUL and what stands behind the NUL counted, are fewer than 2^20, and with a buffer of `cntL nm` cells, the count of c-ares 1.11.0 for the name, the program that the compiler makes without checks comes back with the status of a normal return and the answer `cntL nm + 1`; the buffer holds the bytes of the specification but the last, the one cell behind the buffer holds a 0, and the M cells behind that one, any M from 1 to 2^20, are as they were. The program that it makes of the same source with checks comes back with the status FAULT, and the cell behind the buffer is as it was.

**Which names** (`enc_gt_iff`, `Brownfield/GreenCaresOn.lean`, over the specification alone): for EVERY list of bytes s, `cntL s < (enc s).1.length ↔ endsEscL s`. `endsEscL s` says that the writer accepts the name and that the name ends on an escaped '.', with no closing dot behind it (`a\..` is accepted and is not `endsEscL`): it is False at both of the writer's refusals (an empty label; a label over 63 bytes), so that the name is accepted is a part of the definition and no result. The bytes of the specification are more than the library's count exactly for those names. For them (`enc_on`) the bytes are ONE more than the count, and the last byte is a 0. A refused name that ends on an escaped '.' is OFF the bug (`.\.`: nothing is written, and the count is 3): for a refused name the bytes are those written before the refusal, and they are no more than the count. The half off the bug is the older `enc_le` (`RESULTS-CARES-RELATION.md`).

Until now the overflow of this writer was said for a buffer of any size (`wv_overflow_pair`, `RESULTS-CARES-SHORT.md`), and the library's count was held against the bytes only for the names that fit it. This puts the two together.

## How
- **The count and the bytes, on the bug:** `rel_on`, by the recursion of `rel_main`, label by label. At the last label the scan ends on an escaped '.', so the name's last byte is '.' (`escEnd_last`) and the count is one too small (by the source's own comments the place that it leaves out is a length byte); the writer writes the root's 0 all the same, as its last byte. That is the byte that then lies behind the buffer.
- **The machine:** `wvu_ran` and `wv_overflow_pair` at Lu = `cntL nm`. No new premise but `endsEscL nm`; no theorem of the compiler is touched.

## The closed call (`wv_own_closed`)
`\.` in TWO cells, its count (`cnt_dot`), on a machine whose status cell and buffer cells held a pattern:

| | the answer | the status | the buffer's two cells | the cell behind them | the next |
|---|---|---|---|---|---|
| before the call | | 0xA5A5A5A5A5A5A5A5 | the pattern | the pattern | the pattern |
| without checks | 3 | 0, a normal return | 1, 46 | **0** | the pattern |
| with checks | not said | 1, FAULT | not said | **the pattern** | not said |

Of the row "before the call" the theorem states the status cell and the cell behind the buffer; the buffer's cells and the next cell hold the pattern by the machine's definition.

## Against the image's bytes
`s4/cares_own.py` (`logs/cares1115-own-001.log`) runs each of the 5,471 names of `tools/cares_native.py` in a buffer of its own count. On the 191 names on the bug `s4/image/cares-plain` ends on 191 with a normal return, the answer one more than the room, and exactly one cell behind the buffer written, with a 0; `cares-chk` ends on 191 in FAULT with no cell at or behind the buffer's end changed. On the 5,280 names off the bug the first program ends as `wvu_ran` says and the second as the first end of `wvc_ran` says, with no cell at or behind the buffer's end changed. The three controls (the bytes cut at the room; a '.' for the last 0; one byte more off the bug) pass on none. That is a test of the theorem's words, and no proof. Its limits: the three controls judge the runs WITHOUT checks only, and the counts of the runs with checks have no control; the first control fails on the answer alone and never reaches the cell behind the buffer (the second does); the room is the count of the script's own transcription, not a run of the library's loop; and by the count of the non-author read, 189 of the 191 names on the bug are at most 6 bytes long and two are 64, so a program that is wrong only on names of 7 to 63 bytes would pass. Since row 1122 the script has four controls more (Addendum 2). They read the judgement's text and are no second measurement of the runs (Addendum 3), so the first two of these limits are met in part only; the last two stand.

## Scores
| id | verdict | measured |
|---|---|---|
| OW1 | a record | asked before the pin: `tools/cares_own_check.py`, exit 0, on 191 and 3,436 names on the bug in two populations |
| OW2 | **HOLDS** | bf-1511 `saltbuild EXIT=0`, the first build; 4.0 seconds for the file |
| OW3 | **HOLDS** | the same build; 5.6 seconds for the file |
| OW4 | **HOLDS** | the same build |
| OW5 | **HOLDS** | one build; `rel_on` and `enc_on` on propext and Quot.sound, `enc_gt_iff`, `wv_own_size` and `wv_own_closed` on propext, Classical.choice and Quot.sound; no heartbeat limit is named in either file |
| OW6 | **HOLDS** | bf-1512 `saltbuild EXIT=1`, five errors, at 17, 26, 35, 51 and 65 as written there, each a type mismatch (the last three of an argument; the pin had said so of the third only). What a red shows here: that a proved conjunct does not fit a changed statement, never that the changed statement is false; the third is red by the premise's type alone, whatever `enc_gt_iff` says |
| OW7 | **HOLDS** | `logs/cares1115-own-001.log`, the first run |
| OW8 | **HOLDS** | the two Lean files and the file of the reds are new |

2 to 3 Lean runs were pinned. It took 2.

## What it is not
- **Not the library's call of its writer.** The writer is cut out of `ares_create_query`. There the name's bytes are the front of a longer allocation: the header's 12 stand before them and the 4 of the query's type and class behind them, so the writer's byte too many falls inside the allocation, and, where no EDNS is asked for, the byte behind the allocation is the last one of the class (`RESULTS-CARES-HARM.md`, a test, which has the other case too). Here the buffer is the name's alone, and the byte behind it is the name's last, the root's 0.
- **Not the library's check of 255 bytes on the count,** which in 1.11.0 stands before the allocation and the writer: a name whose count is over 255 never reaches the writer there, and the theorem speaks of such names too.
- **The machine does not compute the count.** `cntL` is the specification's count, and the call is given it as the size of the buffer. That it is the value of the library's counting loop is the subject of older pages (`cntK_eq` in `Brownfield/GreenCaresRel.lean`; `RESULTS-CARES-COUNT-X86.md` for the loop's code); the loop and the writer are not run one after the other here.
- **"Exactly one cell" is said of the cells behind the buffer up to M, any M to 2^20.** `wv_own_size` leaves out two clauses that `wvu_ran` has: that the name's cells and the 512 cells in front of the buffer are as they were. As in `wvu_ran`: of the program's own stack, environment and work cells, and of the rest of the memory, nothing is said; nothing of a name that lies behind the buffer, where the 0 would fall on it (one closed call of that is `wvu_closed_behind`); nothing of what the caller loses with the cell. A cell that held a 0 before holds a 0 after: "written" is the specification's word, and the closed call and the test show it on a pattern.
- **"For no other name" is a sentence about the specification,** `enc_gt_iff`: for a name off the bug the bytes are no more than the count. That the unchecked program then writes no cell behind the buffer follows from `wvu_ran` (all of its bytes stand from the buffer's start, and the cells behind them are as they were). When this page was scored that was not a theorem of its own; since row 1122 it is, `wv_own_off`, for both programs and for the cells up to M behind the buffer (Addendum 2). The test has it on 5,280 names.
- "Comes back", the machine, a cell and the program are what they are in `RESULTS-CARES-SHORT.md`.

## Addendum 1 (2026-12-22): the non-author read (row 1118)
Its verdict: QUERY, 1 HIGH, 2 MEDIUM, 6 LOW. It found no false and no vacuous theorem: `enc_gt_iff` is a true iff for refused names too, `wv_own_size` has a closed instance on the bug, the count is handed to the call as the page says, the pin precedes both logs, and the five theorems are on the three axioms.
- **Its HIGH, corrected in place above:** the title, "In one sentence" and "Which names" had named the set as "every name whose last label ends on an escaped dot". The premise `endsEscL` is narrower: the writer must accept the name. "For those the specification accepts the name" had read as a result and is the definition.
- **Also corrected in place:** the count's missing byte, the two theorems behind the test's judgement and the test's limits, what the five reds show, the case with EDNS, the two clauses that `wv_own_size` leaves out, the table's first row.
- **NOT corrected yet, because a build goes with it:** the docstrings of `Brownfield/S2B/CaresOwn.lean` and `Brownfield/GreenCaresOn.lean` and the headers of `s4/cares_own.py` and `tools/cares_own_check.py` still name the set without "that the writer accepts"; so do the messages of this row's two commits. Owed with them: the machine half off the bug as a theorem of its own, a control for the runs with checks, and reds whose changed statement a green theorem refutes. All of these are done in Addendum 2, but the two commit messages, which stand as they were written.
- PREDICTIONS-CARES-OWN is a pin and stays as it is. Its first way to be shown wrong, a name on the bug that the specification refuses, cannot occur by the definition and was no test of the work; its second, bytes that pass the count by two, is one.

## Addendum 2 (2026-12-22): OFF the bug on the machine, and reds whose statements are shown false (row 1122)
Scored by the 348th vir head against PREDICTIONS-CARES-OWN-2 (c1112a58: pinned before the first build of the two new Lean files, before the first run of the reds and before the first run of the changed script). Two Lean runs: bf-1513, `saltbuild EXIT=0` with no error, which was the first time that Lean saw either new file; and bf-1514, the reds.

**Off the bug, on the machine** (`wv_own_off`, `Brownfield/S2B/CaresOwnOff.lean`): on every machine that calls the writer as `s4/` calls it, with a name without a NUL that is NOT `endsEscL` (the writer refuses it, or the name does not end on an escaped '.'), whose cells, its NUL and what stands behind the NUL counted, are fewer than 2^20, and with a buffer of `cntL nm` cells: the bytes of the specification are at most `cntL nm`; and BOTH programs, the one compiled without checks and the one compiled with them, come back with the status of a normal return and the answer of `wvu_ran` (the number of the bytes, or 4294967295 where the name is refused); the bytes stand in the cells from the buffer's start, and every cell from the bytes' end to M cells behind the buffer's end is as it was, any M from 1 to 2^20. Its premises are those of `wv_own_size`, with `¬ endsEscL nm` where that one has `endsEscL nm`; both also ask, as `wvc_ran` does, that every byte of the name and behind it is below 256, that the table of instruction lengths goes from 1 to 15 (the two programs are those of any such table), and that the return address is canonical. `endsEscL` asks that the NAME end on the escaped '.': a name with a closing dot behind it, as `a\..`, is accepted and OFF the bug (four bytes, and the count is four). It is `wvu_ran` and the first end of `wvc_ran` at that size, with `enc_le` and the new `cntL_le2` (the count is at most the name's bytes and two); no theorem of the compiler is touched.

With `wv_own_size` the two sides are theorems of the machine now: on the bug the one cell behind the buffer is written with a 0 without checks, and with checks the run ends in FAULT; off the bug both programs return normally and none of the M cells behind the buffer is changed. For a refused name "the bytes" are those written before the refusal.

**The closed call off the bug** (`wv_own_off_closed`): the name `a` in THREE cells, its count (`cnt_a`), on a machine `cpuN` whose status cell and buffer cells held a pattern. It is an accepted name; there is no closed call of a refused one.

| | the answer | the status | the buffer's three cells | the cell behind them |
|---|---|---|---|---|
| before the call | | 0xA5A5A5A5A5A5A5A5 | the pattern | the pattern |
| without checks | 3 | 0, a normal return | 1, 97, 0 | **the pattern** |
| with checks | 3 | 0, a normal return | 1, 97, 0 | **the pattern** |

Of the row "before the call" the theorem states the status cell and the cell behind the buffer; the buffer's three cells hold the pattern by the machine's definition.

**The machine is back at its caller at one number of steps** (`back_unique`, `Brownfield/S2B/CaresOwnOnly.lean`): for ANY program, any start and any address at which the program has no instruction, two numbers of steps at which the machine is not stopped and stands at that address are equal. `PRu_none` and `PR_none`: neither compiled writer has an instruction at an address below 0x200000000000, for any table of instruction lengths of at most 15; 0x500000, the return address of the closed machines `cpuO` and `cpuN` (and of `s4/`'s step interpreters), is below it, while `s4/run_cares.c` returns into its own code. Every theorem of the machine on this page says "for some number of steps the machine is back, and there ...". Until `back_unique` nothing excluded a second number of steps with another memory, so no changed sentence of that form could be shown false.

**Seven sentences shown FALSE, each by a green theorem:**

| the sentence | false by | on what |
|---|---|---|
| on the bug the bytes fit the count | `fits_false` | `\.`: three bytes, the count 2 |
| on the bug the last of the WRITTEN bytes is a '.' (the name's last byte is one) | `last_dot_false` | `\.`: the last written byte is 0 |
| off the bug the bytes are more than the count | `off_more_false` | the empty name |
| `\.` in two cells, without checks: back, and the cell behind the buffer holds its pattern still | `own_kept_false` | `wv_own_closed`, `back_unique` |
| `\.` in two cells, with checks: back, with the status of a normal return | `own_chk_ok_false` | the same |
| `a` in three cells, without checks: back, and the cell behind the buffer holds a 0 | `off_zero_false` | `wv_own_off_closed`, `back_unique` |
| `a` in three cells, with checks: back, with the status FAULT | `off_fault_false` | the same |

The first three are sentences "for every name" of the specification. The last four are about two closed calls; no sentence "for every name" of the machine is shown false. `attempts/CaresOwnOffReds.lean` tries to prove these seven, each in a namespace of its own, and `tools/cares_own2_pin_check.py` compares the four of the machine with what their green theorems deny, token for token. What a red shows is still that one proof term fails; that NO proof exists is what the green theorem says, and the red does not.

**The image test's four controls more** (`s4/cares_own.py`, `logs/cares1122-own-001.log`, its first run after the change): the three lines of row 1115 as they were, and K1 (on the bug, the bytes cut at the room and the answer not looked at) passes on 0 of 191, K2 (the unchecked runs said to change no cell at or behind the buffer's end) on 0, K3 (the checked runs said to return normally) on 0, K4 (off the bug, the checked runs with one byte more) on 0 of 5,280. They do not widen the population, and they say less than this page said at first (Addendum 3): once the lines above them are full, K1, K3 and K4 are 0 by logic, and only K2 asks the runs something that those lines do not.

### Scores
| id | verdict | measured |
|---|---|---|
| OX1 | a record | asked before the pin: `tools/cares_own2_pin_check.py`, exit 0; `tools/open_census.py` on the three new Lean files, 0 findings |
| OX2 | **HOLDS** | bf-1513; `cntL_le2`, `fits_false`, `last_dot_false`, `off_more_false` as written in the pin; 1.8 seconds for the file |
| OX3 | **HOLDS** | the same build; `wv_own_off` with no premise beyond the pin's |
| OX4 | **HOLDS** | the same build; `wv_own_off_closed` |
| OX5 | **HOLDS** | the same build; `back_unique` with the one premise "no instruction at the address"; 1.4 seconds for the file |
| OX6 | **HOLDS** | the same build; the four theorems as written in the pin |
| OX7 | **HOLDS** | bf-1514 `saltbuild EXIT=1`, seven errors, at lines 19, 28, 39, 51, 62, 74 and 85, one in each mutant, none a timeout. R1 and R2: "Type mismatch" (`cntL s + 1` for `cntL s`; `some 0` for `some 46`). R3: "omega could not prove the goal"; the constraint that it prints, the bytes at most the count, is `enc_le` and the negated goal at once, and the message does not tell them apart. R4 to R7: "Application type mismatch", each at the one conjunct that the mutant changed |
| OX8 | **HOLDS** | ONE build for the two new files (three were allowed). Thirteen axiom lines: `cntL_le2` and `back_unique` on propext and Quot.sound, the other eleven on propext, Classical.choice and Quot.sound. No heartbeat limit and no `sorry` in either file. The seven lines of `GreenCaresOn.lean` and `CaresOwn.lean` read as in bf-1511 but for their line numbers |
| OX9 | **HOLDS** | `logs/cares1122-own-001.log`, the first run after the change, `CARES-OWN-END ok` |
| OX10 | **HOLDS** | `tools/cares_own2_pin_check.py . 5a42d856` again at the close, exit 0: the code tokens of the two older Lean files are equal (865 and 1,147) |

2 to 3 Lean runs for the green and one for the reds were pinned. It took 1 and 1. The pin had said that a first build red by a slip of proof text was likely; there was none.

**Corrected with it, in comments only:** the docstrings of `Brownfield/S2B/CaresOwn.lean` and `Brownfield/GreenCaresOn.lean` and the headers of `s4/cares_own.py` and `tools/cares_own_check.py` name the set as `endsEscL`, "the writer accepts the name and its last label ends on an escaped '.'".

### What Addendum 2 does not say
- What this page does not say above: that the library calls its writer so, that the machine computes the count, anything of the library's check of 255 bytes.
- `wv_own_off` names LESS than `wvu_ran` and `wvc_ran`: the name's own cells and the 512 cells in front of the buffer are left out. Nothing of a cell further than M behind the buffer, nor of the program's own stack and work cells.
- "Back at one number of steps" is said for a caller whose address is below the program. For a caller inside the program's own addresses nothing is said, nor for one above the program's end (`PRu_none` and `PR_none` are for addresses below its base). A machine that is STOPPED at the caller's address is no return, and the four false sentences are about returns.
- OFF the bug includes the names that the writer refuses, and the theorem is the same statement for them; its closed call is of an accepted name only.
- The reds and the seven theorems are about these seven sentences. They are no census of the sentences that a reader could take this page for.

## Addendum 3 (2026-12-22): the non-author read of Addendum 2 (row 1122)
Its verdict: CONCUR, 0 HIGH, 2 MEDIUM, 6 LOW. By a fresh reader that ran no Lean. It found no false and no vacuous theorem, and it derived OX2 to OX10 again from the logs and the files.
- **Its first MEDIUM, corrected in place above:** Addendum 2 had said that the four new controls "show that each clause of a judgement can fail on these runs". Two clauses have no control in the script: that the name's cells are not changed, and that no cell IN FRONT of the buffer is changed.
- **Its second MEDIUM, said in place above and NOT cured:** once the script's first two lines are full, K1, K3 and K4 cannot pass on a call: each asks for the opposite of what those lines already counted. Only K2 uses a judgement that the lines do not. So OX9's new line was not at risk after the first run of row 1115, and the four are a reading of the judgement's text, not a second measurement of the runs. A control that could fail on its own changes the DATA (a run's line with the cell behind the buffer taken out; a FAULT rewritten as a normal return) and asks the first judgement to drop. That was owed for this script and for `s4/sudo_short.py`, whose five controls are of the same kind, and is done since (row 1123): both scripts hold each judgement against every run with ONE thing changed in it, and at the first run every such control accepted 0 runs (`logs/cares1123-own-001.log`: eight kinds of change on the 5,471 names, a changed cell of the name and a cell in front of the buffer among them; the older lines byte for byte as they were). They show that a judgement REJECTS a run that differs so. They test the script's judgements and are no second measurement of the image either.
- **Corrected in place:** 0x500000 is the return address of the closed machines and of the step interpreters, not of `s4/run_cares.c`; nothing is said for a caller above the program's end; "the last byte" of the second false sentence is the last WRITTEN byte; what R3's message shows; the three premises that the page had not named; "every theorem of the machine".
- **The set, once more:** `endsEscL` asks that the NAME end on the escaped '.'. A name with a closing dot behind it, as `a\..`, is accepted and off the bug, and "its last label ends on an escaped '.'" does not say so. The title, "In one sentence", "Which names", Addendum 2 and the README's sentence are corrected. Corrected since in the comments of three Lean files and in two script headers (row 1123: bf-1517, `saltbuild EXIT=0` at its first build, the code tokens of the three files equal and their axiom lines as before but for line numbers). They STAND in the header of `Brownfield/GreenCaresRel.lean`, where a change rebuilds everything above that file, in its copy under `attempts/` and on one page of reds, where they are said of the last label that the recursion reaches, and in three pins.
- **Stands as written:** the message of the commit that brought Addendum 2 says that `back_unique` shows seven sentences false; three of the seven, those of the specification, do not use it. This page has it right in its table.
- What the read could not do: exclude a build that left no log; witness the pin's time from outside; check by the kernel that the call's premise can hold for a refused name (it read that it can).
