# STUDY-SUMMARY: what it cost to prove theorems about our compiler's x86-64 code for existing C, how often we knew the answer before, and what an overflow writes

Fifth form, 2026-12-26. The study closes on Friday 2027-01-08; what is not done then stays on this page as not done.
Each of the five forms was read by a model that had not written it, the third and the fifth in their changed parts only, the fourth and the fifth by a model of another provider. What the reads found is mended here; they changed table 1 and the counts of section 2 most.

**The question.** Take C that already exists and that we did not write. What does it cost to prove a theorem about it and to carry that theorem to the x86-64 code that our compiler makes of it, and how often did we know the answer before we proved it?
**The limit that comes first.** The theorems begin at the output of our translator. That this output does what the C does is tested, on many inputs, and is not proved; and the processor is a model in Lean.
**The programs.**
- zlib `adler32_z` and `crc32_z`, OpenBSD `strlcpy`, musl `__dn_expand`, cJSON `cJSON_Minify`.
- c-ares `ares_create_query`. Two parts of it, how it finds the size of its buffer and the loop that writes the name, each before and after the shipped fix. And the whole function after the fix, with three library calls written out in C and the allocation trusted.
- The unescape loop of sudo, before and after its shipped fix, cut out of its function and rewritten to walk its strings packed in one buffer. The fixed loop once more, together with the loop before it, which finds the size (the *closed program* of table 1): that one walks an array as sudo does, but an array of numbers, each of which stands for one of two strings, and not of addresses; and its allocation is trusted.
- For musl, c-ares and sudo also a fix that an agent (a language model) wrote.
- Two controls: a small program of our own, `sum_copy`, with planted bugs, and sudo's fixed loop cut to one string, with its two checks for room taken out by us (the *planted bug* of table 1).

**Words.**
- **T**: our translator, from clang's unoptimised intermediate code to our own intermediate language. **The machine**: the model of an x86-64 processor; its programs are lists of instructions, and one cell of 8 bytes holds one element of a C array: a byte of a string, or a 32-bit number of `crc32_z`'s table.
- **The specification** of a program: a definition in Lean of what it should return or write.
- **A build**: one logged run of Lean (`logs/bf-N.log`). **A price**: the range of builds, or the plain number of them, that was written down before the work. **A planted mistake**: a wrong statement or a wrong program, made on purpose, that Lean or a test must refuse.
- **Plain** and **hardened**: two outputs of T for one program. The hardened one stops with a fault where it reads a cell that may hold no byte. That is another thing than the **bounds checks** of section 3, which our compiler puts in or leaves out.
- **Steps**, in table 1: a job whose theorem bounds the number of x86 steps.

## 1. What a theorem cost
**94 theorems in 84 files:** the 93 of this folder's three lists (`HEADLINES-BROWNFIELD-*.tsv`) and the one of `cJSON_Minify`.
80 of them are about these programs, in 74 files (median 10; 17 took 3 or fewer); 10 are about two probes of a few lines, `u32_add` and `land`, and 4 about the compiler itself, for every program.

**What the 94 say.** 75 of them begin with a run: *if* the program, run in our intermediate language, ends with a value, then the x86 code comes to the same answer. 74 of these let the code stop for lack of room instead, 12 of them also at an arithmetic overflow. So they do not say that the program ends: one that loops for ever meets such a statement. (Two of the compiler's own, `compile_x86` and `compile_x86_proved`, also say something of a run that goes on: its first n steps take the machine at least n steps, unless the code stops for lack of room or at an overflow. And `compile_x86` covers a run that ends in a fault.) The other 19 ask for no run: given room enough, the x86 code comes to its answer, in 18 of them within a number of steps that the theorem states. For 42 of the 74 there is a second theorem with neither the run nor the stop (`RESULTS-TOTAL-OF.md`); these are not among the 94. The two for the agent's fix of musl still assume that the specification, which counts its own steps, ends within them; `dnM2_x86j_out_answers` does not.
16 of the 94 say what stands in memory afterwards, at least in the buffers that the program writes; the other 78 say nothing of memory.

There are 1,572 logged builds. A file belongs to the first of the 94 theorems, by date, that needed it, and a build is charged once, to the last of the theorems whose files it names or built: 1,183 are charged (596 green, 583 red, 4 without a verdict), and 389 belong to none of the 94.
For a file the median is 9 builds and the largest is 117; 24 of the 84 took 3 or fewer, and 1 of these has none, for it was only ever built together with a later one's. `STUDY-CHARGES.tsv` has the line of each file.

**44 jobs had a price and end in a listed theorem.** 32 ended inside their range, 7 over it, 5 under it. In sum 481 to 952 builds were priced and 743 were made, no build counted for two jobs.
They end in 74 of the 94 theorems. For the last step to the other 20 we found no range and no plain number, at most a ceiling; `STUDY-NOPRICE.tsv` names them. We know of 4 stages before such a last step that had a range of their own, and 4 of them ended inside it: the proofs about the source of sudo's loop, two such stages for `adler32_z`, and a general theorem about memory. They end in no listed theorem, so they are in that file and not in the table; there may be more of them.

| job | priced | made | | the price before it |
|---|---|---|---|---|
| first small probe, the x86 side | 3 to 11 | 12 | over |  |
| crc32_z, plain | 32 to 71 | 64 | inside | 24 to 55: over |
| first small probe, a state of the machine that it can start from | 2 | 2 | inside |  |
| second small probe, at one input | 2 | 2 | inside |  |
| strlcpy, plain | 20 to 35 | 16 | under |  |
| the compiler's theorem in the form that later programs use | 1 to 2 | 1 | inside |  |
| crc32_z and strlcpy, plain, once more from that theorem | 1 to 2 | 1 | inside |  |
| sum_copy, plain | 10 to 17 | 14 | inside | 45 to 107: under |
| sudo's loop with a planted bug, plain | 10 to 17 | 14 | inside |  |
| the same, with the value it returns | 7 to 14 | 10 | inside |  |
| sudo's old loop and the two versions, plain | 13 to 17 | 12 | under |  |
| c-ares count, size, two writers, versions, plain | 42 to 63 | 45 | inside |  |
| c-ares size, hardened | 9 to 16 | 17 | over |  |
| c-ares count, hardened | 10 to 16 | 13 | inside |  |
| c-ares two writers, hardened | 15 to 24 | 27 | over |  |
| c-ares versions, hardened | 6 to 13 | 6 | inside |  |
| sum_copy, hardened | 5 to 9 | 10 | over |  |
| sudo's three programs and the versions, hardened | 25 to 45 | 32 | inside |  |
| strlcpy, hardened | 8 to 13 | 11 | inside | 6 to 10: over |
| adler32_z, hardened | 10 to 21 | 13 | inside | 20 to 40: under |
| crc32_z, hardened | 12 to 16 | 14 | inside |  |
| the agent's fixes of c-ares and sudo, hardened | 18 to 30 | 14 | under |  |
| the whole of ares_create_query | 25 to 63 | 147 | over |  |
| c-ares 1.12.0's writer, hardened, with what it leaves in memory | 2 | 2 | inside |  |
| sudo's old loop and the agent's, hardened, with what they leave in memory | 4 | 8 | over |  |
| strlcpy and sudo's fixed loop, hardened, with what they leave in memory | 4 | 4 | inside |  |
| sum_copy, hardened, with what it leaves in memory | 6 to 10 | 8 | inside |  |
| sudo's loop from its closed program, x86 | 16 to 38 | 21 | inside | 8 to 15: over |
| sudo's loop from its closed program, the closed example | 10 to 22 | 16 | inside |  |
| musl __dn_expand, x86 | 21 to 46 | 32 | inside | 21: over |
| the agent's musl fix, x86 | 12 to 29 | 27 | inside |  |
| the agent's musl fix against the release's | 4 to 9 | 5 | inside |  |
| steps: musl __dn_expand | 10 to 19 | 18 | inside |  |
| steps: strlcpy in its string's length | 8 to 15 | 13 | inside |  |
| steps: sudo's loop | 5 to 10 | 3 | under |  |
| steps: c-ares count, hardened | 3 to 6 | 3 | inside |  |
| steps: c-ares count, plain | 3 | 3 | inside |  |
| steps: the agent's c-ares count | 3 | 4 | over |  |
| steps: adler32_z, hardened | 6 to 11 | 6 | inside |  |
| steps: crc32_z, hardened | 3 | 3 | inside |  |
| steps: c-ares count in its string's length | 10 to 20 | 18 | inside |  |
| steps: sudo's loop in its arguments' length | 14 to 24 | 16 | inside |  |
| cJSON_Minify, from its specification to x86 | 49 to 151 | 34 | under | 49 to 153: under |
| steps: sudo's fixed loop on any input | 2 to 4 | 2 | inside |  |

- **The widest miss** is the whole of `ares_create_query`: 25 to 63 builds were priced and 147 made. That is a floor: seven more probes of that job (bf-719 to 721, 747, 759, 870, 871) are named on none of its result pages.
- **A job's builds are the logs that its own result pages name.** The first form of this table charged a job with every later build of its files, so it had other jobs' builds in it, and 13 of its 26 jobs were inside their price. The second form left out 12 jobs that had a price; they were found by asking of each of the 94 theorems what had been priced before it. The third left out six more, whose price is a plain number, and said that nothing had been written down before them; its reader found five of the six, and one of the six had taken twice its price. `STUDY-PRICES.tsv` has the logs of each job and the pages that name them. A build that was made again after a reader's correction is not counted (bf-1275, bf-1295, bf-1296, bf-1297). With them one verdict would change: the steps of c-ares count, plain, would have 4 builds against a price of 3, which is over.
- **The price is the last one that was written before the job's first build.** For 7 jobs it had replaced an earlier one (last column). By the first price that was written it would be 26 inside, 11 over, 7 under. A price written after a build does not count here: the two writers of c-ares were priced again after two builds, at 23 to 41, and their 27 would be inside that. The x86 half of `cJSON_Minify` was priced again after the first half was built, at 13 to 28, and took 17.
- For 8 jobs the price is a plain number and not a range: 6 took just so many builds, 2 took more. For three of the 8 (the ones with what a program leaves in memory) the files stood ready to be built when the number was written, so there it says less than a price before a proof. Words like "at most 4" with no number beside them are a ceiling and count as no price here.
- What belongs to a job goes by the words of its price: the closed example counts where that price has a line for it, and else not. Where a page of the job holds a total against the price, that total stands: the hardened count of c-ares is 13 with a closed example that its price does not name, and without it 9, which is under. The 34 of `cJSON_Minify` have 4 in them for a fast form that its price does not name; without them it is 30, still under. The 13 for the steps of `strlcpy` have the instance in them, and the price has its number for the checker alone. The range of `adler32_z`, hardened, leaves out 1 to 3 builds that an addendum put on top of it; its 13 are inside either way. The 14 for the agent's fixes of c-ares and sudo leave out five builds (bf-691 to bf-695) of a closed example for which that price has no line; with them it is 19, which is inside. Of the 16 of plain `strlcpy` one was withdrawn before it ran (bf-265), and without it that job is under all the same; plain `sum_copy` had such a one too (bf-310), which its page and this table leave out.
- Three of the prices (plain `strlcpy`, sudo's loop with a planted bug, the compiler's theorem) stand in surveys and not on a page for the job. The one of `strlcpy` calls itself a guess.
- A red build is not a failure by itself: planted mistakes must end red, and the prices count them.
- **The first theorem of a kind pays for the tools** that the later ones use. That follows from the rule of the charges and says nothing about how hard a theorem is.
- Which logs belong to a job, and which sentence of a page is its price, is one reader's choice.
- Builds are not hours, and nothing here says what the same work would cost anybody else.

## 2. Predictions, and what the false ones were wrong about
Before a run we wrote down what it would show, and afterwards we scored it. The 490 result pages have 3,178 numbered rows, most of them such predictions: lines of a table, and on a few pages items of a list. 2,719 hold, 204 are false, 93 hold in part, 6 are not scored, 4 are records, and 152 have no word of a verdict. That goes by the first such word of a row, but a row that says "holds" and has a word like FALSE, FAILS or PART in capitals further on is read as holding in part. **Read 2,719 as a ceiling:** a row that tells a miss in small letters behind its "holds" is counted there, and so is a row whose outcome a trial run had shown before the row was written. `PREDICTIONS-CARES-WHOLE-X86-MAIN` has two of that sort, P1 and P2, and names the trial; how many there are in all is not counted. 9 more table lines have such a word and no number of their own; we read them, and none is a missed prediction.
All 297 rows that read as false or in part were read one by one. 23 of them are no missed predictions. **274 are:**

| kind | what it was wrong about | false | in part |
|---|---|---|---|
| `program` | what is true of the program: a premise its theorem needs, an invariant, which case can occur | 7 | 1 |
| `translator` | what the translator T does with a program: accepts it or not, which fault it shows, what it changes | 7 | 6 |
| `size` | a size or a number of steps of the compiled program | 4 | 0 |
| `proof` | how a proof goes: green at the first build, by the named lemmas, where it fails first | 70 | 13 |
| `planted` | what a planted mistake does: how many errors, at which line, of which kind, or none | 29 | 23 |
| `tool` | what Lean, lake, a sanitizer or a script of the study does | 15 | 5 |
| `record` | the study's own files: which logs belong to a stage, which files changed, how many entries a list has | 25 | 14 |
| `cost` | lines, builds, heartbeats, minutes or memory that the work took | 40 | 15 |
| `none` | no missed prediction: a fault planted on purpose, the prediction was "false" and it is, one half holds and the other was not run, or the word of failure belongs to another thing than the prediction | 7 | 16 |

A row with several misses has the first kind of the table that one of them is of.
- **114 of the 274 are about our own work** (`tool`, `record`, `cost`), 135 about how a proof or a planted mistake would go, and **25 about the program, its translation or its compiled size.**
- **The fourth form of this page had 182 missed predictions here.** Its tool did not know an id like `WS1-2` or `RD1′`, so 280 scored rows were in no count, 50 of them false or in part, and 35 pages were not seen at all, 28 of them about the whole of `ares_create_query` and about sudo's closed program. The reader of another provider found that. We then looked for the same fault in other shapes: scores that stand in lists, an id with words behind it (the reader had found one of these too), and rows that begin with "holds" and go on to a miss. That gave 57 rows more to read, and 42 of them are missed predictions.
- The 8 of the kind `program`: a premise that the proof turned out not to need (`RESULTS-CARES-FAULT`, CF3); two of four loop invariants stated wrong, and one of the four versions that were made wrong on purpose, which is true (`RESULTS-CJSON-SPEC-0A-R`, IV1 and IV3); a premise more for the checked `crc32_z` (`RESULTS-CLOSED-CALLS`, CC2); a bound that a proof needed and the pinned list lacked (`RESULTS-DN-S3`, SP6); a case taken for impossible that is reached (`RESULTS-SUDO-VALUE-2`, UW2); a premise that a lemma of `ares_create_query` lacked (`RESULTS-CARES-WHOLE-S2-2`, WS22-2); and sudo's old loop, said to write past its buffer on an input on which it first reads past the input's end (`RESULTS-SUDO-D6-INTAKE`, DI4).
- **These are counts and no rates.** The rows that hold were not sorted by kind, so the table does not say which kind we get wrong most often. And 274 is a floor, as 2,719 is a ceiling.
- The kinds are one reader's (`STUDY-FALSE.tsv`): the author of this page, who also wrote some of the result pages. A second reader read 293 of the 297 rows. Of the first 190, ten kinds were changed after that. For 103 of the 107 that this form adds it was not shown the author's kinds; it gave the same one for 100, and one of the other three was changed. The last 4 were held to their pages by the reader of the fifth form, who saw the author's kinds.
- "Heartbeats", in the table, are Lean's own measure of the work that a proof takes.

## 3. What an overflow writes
Most theorems about C say that a program is safe. These are about two loops that are not: the name writer of c-ares 1.11.0 (CVE-2016-5180) and the unescape loop of sudo 1.9.5p1 (CVE-2021-3156), both public and repaired for years. Each is compiled from one source twice, without bounds checks and with them.

| program | checks | calls | what the theorem says of the cells | theorem | log |
|---|---|---|---|---|---|
| c-ares 1.11.0, the name writer | off | every | a buffer of 1 to 2^20 cells, whatever its size: a normal return; all bytes that the specification gives for the name stand from the buffer's start on, so those that do not fit stand behind it; up to 2^20 cells behind the later of the two ends, the 512 in front of the buffer and the name are as they were | `wvu_ran` (RESULTS-CARES-SHORT.md) | bf-1558 |
| c-ares 1.11.0, the name writer | both | every | more bytes than the buffer has cells. Off: a normal return, and the bytes that do not fit stand in the cells behind the buffer. On: the status FAULT, and those cells are as they were | `wv_overflow_pair` (RESULTS-CARES-SHORT.md) | bf-1558 |
| c-ares 1.11.0, the name writer | both | every | a name that the writer accepts and that ends on an escaped dot, the bug of CVE-2016-5180, in a buffer of the size that 1.11.0 itself counts for it. Off: a normal return, the ONE cell behind the buffer holds a 0, and up to 2^20 cells behind that one are as they were. On: FAULT, and that cell is as it was | `wv_own_size` (RESULTS-CARES-OWN.md) | bf-1558 |
| c-ares 1.11.0, the name writer | both | every | the same names, and the buffer has the size that the count, compiled without checks, has just returned on the same machine (the step from the one code to the other is a function in Lean, not code): the same two ends, against the cells as they were before the count | `two_pass_frame` (RESULTS-CARES-COUNT-FRAME.md) | bf-1558 |
| c-ares 1.11.0, the name writer | both | one | a buffer of two cells, the number that 1.11.0 counts for the name `\.`, and the name right behind it (the theorem's layout; in the library the type and the class stand there, in one block with the buffer, and the name is elsewhere). Off: the status 0, and the name's own first cell, 92 before, holds 0. On: the status 1, and it holds 92 | `cve_2016_5180_pair` (RESULTS-CARES-HARM.md) | bf-1558 |
| c-ares 1.11.0, the name writer | on | every | the name right behind the buffer: where the bytes fit, a normal return with all of them; where they do not, FAULT, and the buffer is full with the first of them; either way the name, the 512 cells in front and up to 2^20 cells behind the name are as they were | `wvc_ran_behind` (RESULTS-CARES-BEHIND.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | off | every | any bytes for which one pass has a text, a `user_args` of 1 to 2^20 cells, whatever its size: a normal return; the whole text, its last byte made a NUL, stands from the start of `user_args` on, so what does not fit stands behind it; up to 2^20 cells behind the later of the two ends, the 512 in front and the input are as they were | `p1u_ran` (RESULTS-SUDO-SHORT.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | both | every | a text longer than `user_args`. Off: a normal return, and the rest of the text stands in the cells behind the buffer. On: FAULT, and those cells are as they were | `p1_overflow_pair` (RESULTS-SUDO-SHORT.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | both | one | the arguments `\` and `a`, the string `bc` right behind them, a `user_args` of the four cells that sudo's caller computes (CVE-2021-3156). Off: the status 0, and the two cells behind the buffer, 0x77 before, hold 99 and 0. On: the status 1, and they hold 0x77 | `cve_2021_3156_pair` (RESULTS-SUDO-HARM.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | on | every | any bytes, one at least: a normal return with the text where there is one that fits; else FAULT, and `user_args` holds what the loop had written; either way up to 2^20 cells behind the buffer are as they were | `p1c_ran_full` (RESULTS-SUDO-BUFFER.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | on | every | whole arguments, one at least, and at least the room that sudo's caller computes: if one ends in an unescaped backslash, the end is FAULT **or a normal return**, and in both the buffer has a NUL where the right text has a backslash; the cells behind the buffer are as they were. The checks stop the overflow and do not mend the text | `p1c_ran_args_full` (RESULTS-SUDO-BUFFER.md) | bf-1558 |
| sudo 1.9.5p1, the unescape loop | both | one | the one argument `\`, two NULs behind its own, two cells: with checks and without them a normal return, two NULs in the buffer where the right text is `\` and NUL (`own_fit_input`), and the cell behind the buffer as it was. No check sees this one | `p1_own_fit_pair` (RESULTS-SUDO-OWN-FIT.md) | bf-1558 |
| no program named | off | any program | if a Boolean reading of the program finds that no length reaches a value, and the word machine of the compiler, which checks every index, runs the call with other lengths to its end without a fault, in room and on live cells, then the code without checks comes to its end too, called with the lengths as they are, and with the same memory | `blind_x86` (RESULTS-OVERFLOW.md) | bf-1558 |

The 13 theorems of this table are others than the 94 of section 1. None of the 13 begins with a run of our intermediate language or lets the code stop for lack of room. (The last of them, about any program, begins with a run of the compiler's word machine.)

**How to read it:**
- **"Every" is every call that the premises allow:** the buffers at the addresses that the runs of the compiled bytes use (`s4/`); the input at most 2^20 cells long (for the writer: the name, its NUL and what stands behind it, together; in the first four rows fewer than 2^20); and, unless the row says otherwise, the input 2^29 cells in front of the buffer.
- **In sudo's rows** `user_args` is the buffer for the joined arguments. Its size, as the loop is told it, and the number of arguments are constants compiled into the program, so "every" is there: every such program, the number of arguments not 0, and every call of it. "One pass has a text": the loop, followed over the input by its specification, comes to its end without reading behind the input.
- **A normal return:** the machine has not stopped, it stands at its caller's address, the stack pointer is where a return leaves it, and the status cell reads 0. **FAULT** is the same return with the status 1, which a failed check gives. The two rows that say "the status 0" and "the status 1" say only the address and the status, on both sides; in both that cell read 0 before the call too, so there the 0 does not show that it was written.

**What the table is not:**
- **Not the libraries' own binaries.** The code is what our compiler makes of T's output; see the limit at the top of this page.
- **Not c-ares's own block of memory.** In the rows above the buffer is the name's alone. The library allots one longer block: 12 bytes of header, the bytes of the name, and 4 of type and class. There the writer's byte too many falls inside the block, the type and the class go one place further, and the byte behind the block is the last one of the class. (With the EDNS option the block is 11 bytes longer; on the name `\.` the byte behind the block was then a 0, which is the last of that option's bytes and none of the class.) That is what a test of the library's own function shows (`RESULTS-CARES-HARM.md`), and no theorem.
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
| 4 | this page, its counts held to scripts of the tree (`tools/study_page.py`) | this is its fifth form |
| 5 | two reads of this page by people or models who did not write it, one of them by another provider's model | met: each of the first three forms was read by one model of the author's provider, the fourth by a model of another provider, and what the fifth changed by a model of that provider again. Rows 5 and 6 of this table, and what the page says of its reads at its head and at the end of section 2, are later than these reads |
| 6 | one build of the folder from a fresh clone, on a machine that did not make the proofs | met on 2026-12-26 for the 107 theorems of this page (the 94 of section 1 and the 13 of section 3), not for the whole folder. A hosted runner of GitHub (x86-64 Linux, 4 cores, 16 GB) took the repository at commit c03c860d3d and built 684 of this folder's 997 library files (683 under `Brownfield/`, and `../k7/K7/TimeSim.lean`), those that the 107 need, with the files of the other projects that they import, in 72 minutes. Then it printed the axioms of each of the 107: the usual three, and no other. It was the workflow's first run. mathlib was not built: it came compiled, from mathlib's own cache. **The other 313 files were not built there;** 25 of them do not compile, 24 of these by design (`../AXIOM-WALK.md`). Nor did the run make the Lean files that hold our translator's output again: it took them from the repository. The workflow is `../.github/workflows/fresh-build.yml`; the record is `logs/fresh-build-1.log` and `logs/fresh-build-1.out` |
| | the search for axioms beyond the usual three, over the compiled library files of this folder at commit 1522799689b3 | met: none found in 968 of 997 files. **29 are not read**; `../AXIOM-WALK.md` says which |

After the close this folder changes only by corrections. No function is added after `cJSON_Minify`.

## 5. How to print the numbers again
From this folder in a full checkout, with Python alone: `python3 -I tools/study_page.py --layer . check`. It runs the other four, builds the three tables and the sentences with counts from what they print, and compares them with this page; then it lists the numbers of sections 1 to 3 that no tool prints.
The other four by themselves: `tools/study_cost.py` (`totals`, `charges`, `prices`) · `tools/study_says.py` (`totals`, `rows`) · `tools/study_verdicts.py` (`totals`, `rows`, `kinds`) · `tools/study_overflow.py` (`check`, `hashes`). Each has a `--selftest`, and its header says what it can not see.
