# STUDY-SUMMARY: what it cost to carry theorems about existing C down to x86-64 code, how often we knew the answer before, and what an overflow writes

First form, 2026-12-26. The study closes on Friday 2027-01-08; what is not done then stays on this page as not done.
No reader but its author has read this page yet.

**The question.** Take C that already exists and that we did not write. What does it cost to prove a theorem about it and to carry that theorem to the x86-64 code that our compiler makes of it, and how often did we know the answer before we proved it?
**The programs.** zlib `adler32_z` and `crc32_z`; OpenBSD `strlcpy`; musl `__dn_expand`; c-ares `ares_create_query`, whole and in parts, with its shipped fix and one written by an agent; the unescape loop of sudo, old and fixed, cut out of its function and rewritten to walk its strings packed in one buffer; cJSON `cJSON_Minify`; and one small program of our own, `sum_copy`, with planted bugs, as a control.
**Words.** T: our translator from clang's unoptimised intermediate code to our IR. The machine: a model of an x86-64 processor in Lean; its programs are lists of instructions, and one cell of 8 bytes holds one byte of the C. A build: one logged run of Lean (`logs/bf-N.log`). A price: the range of builds that was written down before the work. A planted mistake: a wrong statement or a wrong program, made on purpose, that Lean or a test must refuse.

## 1. What a theorem cost
**94 theorems in 84 files:** the 93 of this folder's three lists (`HEADLINES-BROWNFIELD-*.tsv`) and the one of `cJSON_Minify`. There are 1,572 logged builds. Each is charged once, to the first of these theorems, by date, that needed the file it built: 1,144 are charged (569 green, 571 red, 4 without a verdict), and 428 belong to none of the 94.
For a file the median is 9 builds and the largest is 116; 26 of the 84 took 3 or fewer. `STUDY-CHARGES.tsv` has the line of each file.

**26 jobs had a price and end in a listed theorem.** 13 ended inside their range, 8 over it, 5 under it. In sum 376 to 777 builds were priced and 630 were spent.

| job | priced | spent | |
|---|---|---|---|
| first small probe, the x86 side | 3 to 11 | 16 | over |
| crc32_z, plain | 32 to 71 | 55 | inside |
| sudo's old loop and the two versions, plain | 13 to 17 | 12 | under |
| c-ares count, size, two writers, versions, plain | 42 to 63 | 51 | inside |
| c-ares size, hardened | 9 to 16 | 23 | over |
| c-ares count, hardened | 10 to 16 | 15 | inside |
| c-ares two writers, hardened | 15 to 24 | 29 | over |
| sum_copy, hardened | 5 to 9 | 12 | over |
| sudo's three programs and the versions, hardened | 25 to 45 | 34 | inside |
| strlcpy, hardened | 6 to 10 | 8 | inside |
| adler32_z, hardened | 20 to 40 | 10 | under |
| crc32_z, hardened | 12 to 16 | 11 | under |
| the whole of ares_create_query | 25 to 63 | 135 | over |
| sudo's loop from its closed program, x86 | 16 to 38 | 45 | over |
| musl __dn_expand, x86 | 21 to 46 | 32 | inside |
| the agent's musl fix, x86 | 12 to 29 | 25 | inside |
| the agent's musl fix against the release's | 4 to 9 | 11 | over |
| steps: musl __dn_expand | 10 to 19 | 10 | inside |
| steps: strlcpy in its string's length | 8 to 15 | 9 | inside |
| steps: c-ares count | 3 to 6 | 4 | inside |
| steps: the agent's c-ares count | 3 | 5 | over |
| steps: adler32_z, hardened | 6 to 11 | 7 | inside |
| steps: crc32_z, hardened | 3 | 1 | under |
| steps: c-ares count in its string's length | 10 to 20 | 18 | inside |
| steps: sudo's loop in its arguments' length | 14 to 24 | 15 | inside |
| cJSON_Minify, from its specification to x86 | 49 to 153 | 37 | under |

- **The widest miss** is the whole of `ares_create_query`: 25 to 63 builds were priced and 135 spent.
- A red build is not a failure by itself: planted mistakes must end red, and the prices count them.
- **The first theorem of a kind pays for the tools** that the later ones use. That follows from the rule and says nothing about how hard a theorem is.
- **The window of the count was changed after a first table had been seen.** It counted each job to its first green build only and left out the files with the closed examples, and 13 of the 26 jobs were under their price. The prices include the closed examples and the planted mistakes, most of which come after the first green, so the count now has those files and runs 24 hours past it. With those files and the old window 10 jobs are under (column `to_green` of `prices`).
- Which files belong to a job, and which sentence of a page is its price, is one reader's choice, written in `STUDY-PRICES.tsv` with the quotation.
- Builds are not hours, and nothing here says what the same work would cost anybody else.

## 2. Predictions, and what the false ones were wrong about
Before a run we wrote down what it would show, and afterwards we scored it. The 490 result pages have 2,817 numbered table rows, most of them such predictions. By the first verdict word of each row 2,483 hold, 158 are false, 32 hold in part, 5 are not scored, 4 are records, and 135 have no such word. **Read 2,483 as a ceiling:** a row that says "holds, but for the count in it, which is false" is counted there.
All 190 rows that read as false or in part were read one by one. Seven of them are no missed predictions. **183 are:**

| kind | what it was wrong about | false | in part |
|---|---|---|---|
| `program` | what is true of the program: a premise its theorem needs, an invariant, which case can occur | 5 | 0 |
| `translator` | what the translator T does with a program: accepts it or not, which fault it shows, what it changes | 5 | 3 |
| `size` | a size or a number of steps of the compiled program | 4 | 0 |
| `proof` | how a proof goes: green at the first build, by the named lemmas, where it fails first | 45 | 3 |
| `planted` | what a planted mistake does: how many errors, at which line, of which kind, or none | 27 | 8 |
| `tool` | what Lean, lake, a sanitizer or a script of the study does | 10 | 2 |
| `record` | the study's own files: which logs belong to a stage, which files changed, how many entries a list has | 27 | 8 |
| `cost` | lines, builds, heartbeats, minutes or memory that the work took | 28 | 8 |
| `none` | no missed prediction: a fault planted on purpose, or the prediction was "false" and it is | 7 | 0 |

A row with several misses has the first kind of the table that one of them is of.
- **83 of the 183 are about our own work** (`tool`, `record`, `cost`), 83 about how a proof or a planted mistake would go, and **17 about the program, its translation or its compiled size.**
- The five of the kind `program`: a premise that the proof turned out not to need (`RESULTS-CARES-FAULT`, CF3); two of four loop invariants stated wrong (`RESULTS-CJSON-SPEC-0A-R`, IV1); a premise more for the checked `crc32_z` (`RESULTS-CLOSED-CALLS`, CC2); a bound that a proof needed and the pinned list lacked (`RESULTS-DN-S3`, SP6); and a case taken for impossible that is reached (`RESULTS-SUDO-VALUE-2`, UW2).
- **These are counts and no rates.** The rows that hold were not sorted by kind, so the table does not say which kind we get wrong most often.
- The kinds are one reader's (`STUDY-FALSE.tsv`): the author of this page, who also wrote some of the result pages.

## 3. What an overflow writes
Most theorems about C say that a program is safe. These are about two loops that are not: the name writer of c-ares 1.11.0 (CVE-2016-5180) and the unescape loop of sudo 1.9.5p1 (CVE-2021-3156), both public and repaired for years. Each is compiled from one source twice, without bounds checks and with them.

| program | checks | calls | what the theorem says of the cells | theorem | log |
|---|---|---|---|---|---|
| c-ares 1.11.0, the name writer | off | every | a buffer of 1 to 2^20 cells, whatever its size: a normal return; all bytes that the specification gives for the name stand from the buffer's start on, so those that do not fit stand behind it; up to 2^20 cells behind the later of the two ends, the 512 in front of the buffer and the name are as they were | `wvu_ran` (RESULTS-CARES-SHORT.md) | bf-1558 |
| c-ares 1.11.0, the name writer | both | every | more bytes than the buffer has cells. Off: a normal return, and the bytes that do not fit stand in the cells behind the buffer. On: the status FAULT, and those cells are as they were | `wv_overflow_pair` (RESULTS-CARES-SHORT.md) | bf-1558 |
| c-ares 1.11.0, the name writer | both | every | a name on the bug of CVE-2016-5180 (it ends on an escaped dot) in a buffer of the size that 1.11.0 itself counts. Off: a normal return, the ONE cell behind the buffer holds a 0, and up to 2^20 cells behind that one are as they were. On: FAULT, and that cell is as it was | `wv_own_size` (RESULTS-CARES-OWN.md) | bf-1558 |
| c-ares 1.11.0, the name writer | both | every | the same names, and the buffer has the size that the compiled count has just returned on the same machine (the step from the one code to the other is a function in Lean, not code): the same two ends, against the cells as they were before the count | `two_pass_frame` (RESULTS-CARES-COUNT-FRAME.md) | bf-1558 |
| c-ares 1.11.0, the name writer | both | one | the name `\.` right behind the two cells that 1.11.0 allots for it. Off: a normal return, and the name's own first cell, 92 before, holds 0. On: FAULT, and it holds 92 | `cve_2016_5180_pair` (RESULTS-CARES-HARM.md) | bf-1558 |
| c-ares 1.11.0, the name writer | on | every | the name right behind the buffer: where the bytes fit, a normal return with all of them; where they do not, FAULT, and the buffer is full with the first of them; either way the name, the 512 cells in front and up to 2^20 cells behind the name are as they were | `wvc_ran_behind` (RESULTS-CARES-BEHIND.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | off | every | any bytes for which one pass has a text, a `user_args` of 1 to 2^20 cells, whatever its size: a normal return; the whole text, its last byte made a NUL, stands from the start of `user_args` on, so what does not fit stands behind it; up to 2^20 cells behind the later of the two ends, the 512 in front and the input are as they were | `p1u_ran` (RESULTS-SUDO-SHORT.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | both | every | a text longer than `user_args`. Off: a normal return, and the rest of the text stands in the cells behind the buffer. On: FAULT, and those cells are as they were | `p1_overflow_pair` (RESULTS-SUDO-SHORT.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | both | one | the arguments `\` and `a`, the string `bc` right behind them, a `user_args` of the four cells that sudo's caller computes (CVE-2021-3156). Off: a normal return, and the two cells behind the buffer, 0x77 before, hold 99 and 0. On: FAULT, and they hold 0x77 | `cve_2021_3156_pair` (RESULTS-SUDO-HARM.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | on | every | any bytes, one at least: a normal return with the text where there is one that fits; else FAULT, and `user_args` holds what the loop had written; either way up to 2^20 cells behind the buffer are as they were | `p1c_ran_full` (RESULTS-SUDO-BUFFER.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | on | every | whole arguments, one at least, and at least the room that sudo's caller computes: if one ends in an unescaped backslash, the end is FAULT **or a normal return**, and in both the buffer has a NUL where the right text has a backslash; the cells behind the buffer are as they were. The checks stop the overflow and do not mend the text | `p1c_ran_args_full` (RESULTS-SUDO-BUFFER.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | both | one | the one argument `\`, two NULs behind its own, two cells: with checks and without them a normal return, two NULs in the buffer where the right text is `\` and NUL, and the cell behind the buffer as it was. No check sees this one | `p1_own_fit_pair` (RESULTS-SUDO-OWN-FIT.md) | bf-1558 |
| no program named | off | any program | if a Boolean reading of the program finds that no length reaches a value, and the run with the longer lengths ends without a fault, in room and on live cells, then the code called with the shorter lengths comes to its end too, with the same memory | `blind_x86` (RESULTS-OVERFLOW.md) | bf-1558 |

**"Every" is every call that the premises allow:** the buffers at the addresses that `s4/` uses, the input at most 2^20 cells long (for the writer: the name, its NUL and what stands behind it, together), and, unless the row says otherwise, the input 2^29 cells in front of the buffer.
**What the table is not:**
- **Not the libraries' own binaries.** The code is what our compiler makes of T's output. The step from the C to T's output is tested and is not a theorem, and the machine is a model.
- **Not the whole functions.** In the library a check of 255 bytes stands before the c-ares writer, and the loop of sudo was cut out and rewritten as said above.
- **Nothing about a return address.** The layout keeps the program's own stack and work cells apart from the buffer, and no theorem here speaks of an overflow that reaches them, or of what the lost bytes meant to the caller.
- **Not a word on `cJSON_Minify` in x86 where a string or a comment is not closed** (CVE-2019-11834, CVE-2019-11835): its x86 theorem leaves those texts out.
- The sentences were written by hand from the statements. The tool ties each to a hash of its statement; whether the sentence is right is for a reader.

## 4. What was to be done, and where it stands on 2026-12-26
| | what | state |
|---|---|---|
| 1 | all that was built is public and merged | met: pull requests #185, #190, #191, #192 |
| 2 | the two pages of predictions that had been written and not run are scored | met |
| 3 | `cJSON_Minify` has its theorem about x86 code | met |
| 4 | this page, every number from a script of the tree | this is its first form |
| 5 | two reads of this page by people or models who did not write it, one of them by another provider's model | **not done** |
| 6 | one build of the folder from a fresh clone, on a machine that did not make the proofs | **not done** |
| | the search for axioms beyond the usual three, over all compiled files at the merged commit | **running; no result here yet** |

After the close this folder changes only by corrections. No function is added after `cJSON_Minify`.

## 5. How to print the numbers again
From this folder in a full checkout, with Python alone:
`python3 -I tools/study_cost.py --layer . totals` (also `charges`, `prices`) · `python3 -I tools/study_verdicts.py --layer . totals` (also `kinds`) · `python3 -I tools/study_overflow.py --layer . check`. Each has a `--selftest`, and its header says what it can not see.
The one number without a script is the 13 of 26 in the note on the window: it is from the first form of the count, which was not kept.
