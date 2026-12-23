# RESULTS-CARES-COMMENTS: seventeen lines of comments and docstrings in five Lean files changed, the files still elaborate, and the own axiom lines of nine modules are what they were (row 1154)

Scored 2026-12-22 by the 361st vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-COMMENTS (0b522eb8, committed 23:40:00; the build's log starts 23:40:06, six seconds later). One Lean run, bf-1551, 158.8 s by its own stamps. The five Lean files at the score are the pin's, byte for byte (`git diff --quiet 0b522eb8 -- Brownfield attempts`, rc 0; the five hashes of the pin).

**What this page says, and on what.** No statement and no proof of the five files changed: that is tools/comments_only.py at the pin (five EQUAL outside comments, the numbers of lines unchanged), not this build. The build shows that the seven modules which it built still elaborate without an error (two of the nine that hold or import the five were replayed), and that each prints the axiom lines that its green log has. **Whether a new comment is true of its theorem is not checked by any of this**: the new sentences were written from two non-author reads and read by their author alone.

| | Prediction | Measured (bf-1551) | |
|---|---|---|---|
| CO1 | one build of `Brownfield.S2B.OneRun` and `Brownfield.S2B.TwoPassImageOnly`: `saltbuild EXIT=0`, 0 errors in both of Lean's orders | `saltbuild EXIT=0`; `COUNTS err=0`; 0 and 0 errors in the two orders | **HOLDS** |
| CO2 | the 69 own axiom lines of the nine modules byte-equal, in order, to those of their green logs | nine of nine EQUAL, 69 lines (`python3 -I tools/own_axiom_lines_two_pass.py logs logs/bf-1551.log`: "modules DIFFERENT: 0") | **HOLDS** |
| CO3 | seven `Built` among the nine (TwoPass, TwoPassCode, TwoPassCodeAt, TwoPassImage, TwoPassImageOnly, CallerImage, OneRun), two `Replayed` (TwoPassFrame, CallerCode); the less sure one TwoPassImageOnly | those seven `Built` (8.2 s, 138 s, 2.0 s, 3.3 s, 3.8 s, 4.2 s, 5.1 s) and those two `Replayed`; in the whole log 7 `Built` lines and 215 `Replayed` | **HOLDS**, the less sure one too |
| CO4 | 62 of the 69 lines printed by Lean in this run, 7 lake's copies | follows from CO3 and the table of the pin: 4 + 4 + 12 + 15 + 6 + 9 + 12 = 62 from the seven built modules; TwoPassFrame 3 and CallerCode 4 are copies of stored lines | **HOLDS** |
| CO5 | against fe818714, pin and score together: `M` the five Lean files and four tools; `A` tools/comments_only.py, two pages, one log; nothing under `attempts/` | `git diff --name-status fe818714` at this commit: 9 `M` (those), 4 `A` (those) | **HOLDS** |

## What the build adds to what was known of lake

- **A docstring is in what an importer's trace takes in; a header comment is not.** TwoPassCodeAt and TwoPassImageOnly have the text that they had and were built again; TwoPassCode's change outside its header is one docstring line. TwoPassFrame and CallerCode reach TwoPass, whose change is in its header comment, and were replayed, as at bf-1546.
- **The trace reaches through imports.** TwoPassImageOnly imports TwoPassImage alone, and TwoPassImage's own change is in its header comment: it was built because TwoPassCode stands three imports under it. This is one run of one toolchain (v4.32.0-rc1); it fits the reading of the toolchain's source in the pin and proves no rule.
- Warnings: for each of the nine modules the number of `warning:` lines that name its file is the number in its green log (TwoPassImageOnly 1, CallerCode 4, the other seven 0). `sorry`, `timeout` and `heartbeat` occur 0 times in the log in any case (the same search reads 215 for `Replayed`).

## Limits

- **No sentence is checked by the build.** A non-author read the seventeen new lines against their statements the same night (row 1156): none false with its premise supplied; 1 MEDIUM, 6 LOW, 6 NOTES. Taken on this page and on two others: the wrong "two" of the hashes, the checker cited where it cannot reach, "nine modules elaborate", the tool's limits, a copy of "end" on RESULTS-CARES-TWO-PASS, a flat sentence on RESULTS-CARES-ONE-RUN. **WAITING FOR A BUILD (row 1159):** the MEDIUM, an OLD sentence of `TwoPass.lean`'s header whose list of `two_pass`'s premises leaves out the table of lengths and the two canonical return addresses; `CallerImage.lean` lines 7 and 22, a bound without its premise on the table; `OneRun.lean` line 8, "the image holds no call of the count", which no theorem says and which reads two ways (the count's own code has calls); `TwoPassImage.lean` line 95, a copy of "where the writers end"; `OneRun.lean` line 31, "the model's length of a call", where the 5 is the assembler's. The cross-read by a model of another provider is still owed.
- **The reds were not run again.** Nine files under `attempts/` import one of the nine modules. No file changed its number of lines and no text outside comments changed, so no pinned site moves; each red's record is of the commit that scored it. The same was true of row 1149's build (seven reds then), and no page said so.
- **CO2 cannot see a docstring.** That the five docstring lines are in the built modules rests on the files' hashes and on CO3 (the importers were built again).
- **tools/comments_only.py reads text, not Lean,** and knows no character literal; its selftest has three plants. A non-author read it (row 1156) and found four shapes outside a comment that it calls EQUAL and that its header does not name: a raw string, a name in guillemets, an interpolated string with a string inside, and a docstring that `#guard_msgs` tests; and its count of quotes can stay even in the case that the header does name. None of the shapes occurs in the five files (the reader's counts, each with a control), so the five EQUAL stand. Since row 1159 the tool refuses a file that holds one of them, with no verdict (NOT JUDGED, rc 1; five more plants in its selftest, eight of eight as wanted), and the five files of this row are still five EQUAL under it. The list of refused shapes is what one reader found, not a proof that there is no other. From the same row tools/own_axiom_lines_two_pass.py ends with rc 1 on a DIFFERENT, an error or a red EXIT (the read: its rc was 0 whatever it found); on bf-1551 it is 0, on bf-1547 it is 1.
- **Seven of the 69 lines compare a copy with its origin** (CO4).
- **The call's reach is now in the Lean headers and is still a limit of the theorems,** not a repair: at `AH` the caller's call is no call of five bytes. Row 1155 prices a caller within reach.

## The files

Changed: `Brownfield/S2B/TwoPass.lean`, `TwoPassCode.lean` (through `tools/mk_two_pass_code.py`), `TwoPassImage.lean` (through `tools/mk_two_pass_image.py`), `CallerImage.lean`, `OneRun.lean`; `tools/own_axiom_lines_two_pass.py` (nine modules; its own name), `tools/caller_image_sites.py` (its own name). New: `tools/comments_only.py`, the two pages, `logs/bf-1551.log` (sha256/16 61c34d9e8e6cf192). `python3 -I tools/check_generated.py`: rc 0 at the pin, which says nothing of this row's two generators (it does not name them, and they have no compare mode: a reader's finding); what covers them is the byte comparison of their outputs in the pin.

## The NOTES of the two reads, one by one (the third commit of this row; no Lean file in it)

The two reads of row 1152 had findings left in Lean files (taken by the pin of this row) and 30 NOTES (8, 10 and 12) that row 1152 did not go through. Each is taken or answered here. "Taken" names the place; the pages changed are RESULTS-CARES-CALLER-IMAGE, -ONE-IMAGE, -ONE-RUN, -CALLER, -TWO-PASS, -COUNT-FRAME, -CODE-AT and -IMAGE-ONLY, and tools/one_run_sites.py (its header alone).

| read | NOTE | what it says | taken or answered |
|---|---|---|---|
| rows 1149, 1150; row 1149 | 6 | of TPc2's 48 EQUAL lines, 8 were printed by Lean and 40 are lake's copies | taken: the TPc2 cell of RESULTS-CARES-TWO-PASS; CO4 above says it for this build |
| | 7 | TPc3 is an inference from one run and says nothing for a docstring | answered by this build: CO3 is the docstring's case |
| | 8 | seven reds import the rebuilt modules, were not run again, and no page said so | answered: true of row 1149's build; said for this one in the pin and above (nine reds now) |
| | 9 | "all three codes end under": the theorems bound where an instruction STARTS | taken: TwoPassCode.lean line 5 |
| | 10 | "met only inside the proof of `kv_ran_frame_closed`" | taken: RESULTS-CARES-COUNT-FRAME (every closed call that goes through `kv_ran_frame`) |
| | 11 | "the generators" in two read-status lines: neither module is generated | taken: RESULTS-CARES-CODE-AT, RESULTS-CARES-IMAGE-ONLY |
| | 12 | "a caller in x86 instructions is not written" was overtaken by row 1147 | taken at row 1152 on RESULTS-CARES-TWO-PASS |
| | 13 | a tool's usage line has its old name; a commit subject counts eight for ten | taken: the tool names itself. The subject is in a commit and stays |
| rows 1149, 1150; row 1150 | 3 | R1 is refuted by the module's first theorem and two lemmas; nobody wrote the lines | taken: RESULTS-CARES-CALLER-IMAGE, as the reader's finding; still not written |
| | 4 | `omega`'s message names a number of bytes, not an address | taken: the same line |
| | 5 | "the count's code is far smaller": no theorem states a size | taken: the same line |
| | 6 | "ends at most" where the theorem bounds a start | taken: CallerImage.lean line 22. PREDICTIONS-CARES-CALLER-IMAGE has the same word in its line 9; it is a pin and stays as pinned: read "starts" |
| | 7 | the site tool was added with the score; nothing in the tree shows that it was unchanged since the pin | answered: true, and nothing can show it now. Row 1151's pin holds its site tool. The usage line is taken |
| | 8 | CI5's cell lists six new files; there are seven | taken: the cell |
| | 9 | "all three" has two meanings | taken: the headline names the three lists |
| | 10 | row 1147's limit on the return address has no line that points at `ret_canonical` | taken: RESULTS-CARES-CALLER |
| | 11 | what no mutant reaches is more than the page's list | taken: the list |
| | 12 | vacuity: every published theorem is met in a closed line | no change asked. Kept here: the closed theorem does not state that the answer cell held 2 before the run; that is `ansC`, used as a premise |
| row 1151 | 9 | the statements carry three machines on one run; which code each stretch fetches is in the proofs | taken: RESULTS-CARES-ONE-RUN |
| | 10 | the image holds no call of the count | taken: the page, and OneRun.lean's header |
| | 11 | the definitions settle that the image holds no instruction at `retA`; no theorem says it | taken on the page as the reader's reading; row 1155 prices it |
| | 12 | "the same run": `one_run_c` is another program with its own numbers | taken: the docstring of `one_run_c`, and the page |
| | 13 | the closed calls are weaker than the theorems, and the prose claims no more | no change asked |
| | 14 | three theorems have no axiom line of their own | taken: the page |
| | 15 | what the site tool's "True" does not rest on | taken: the tool's header |
| | 16 | each red's sentence claims no more than its log line | no change asked |
| | 17 | nine runs against a price of 6 to 8 | taken at row 1152 on the page |
| | 18 | the pin says the reds are cut from the module; three of four are | answered: PREDICTIONS-CARES-ONE-RUN is a pin and stays as pinned; the fourth, R2, is the tool's own text, as the tool's header says |
| | 19 | the score was committed 86 seconds after the run | answered: true, and the wrong correction that the read's MEDIUM found was written in those seconds, before any reader had seen the page |
| | 20 | seven pages were uncommitted in the worktree while the read ran | answered: true; the reader judged the commit. Nothing on a page |

**Four hashes on earlier pages are of the modules before this row.** RESULTS-CARES-CALLER-IMAGE and RESULTS-CARES-ONE-RUN (and the two pins) name sha256/16 1ab1e7a1a212930c and 21028684320ceb49 for CallerImage.lean and OneRun.lean; PREDICTIONS-CARES-TWO-PASS names c877114df1c534ca and f939ace368d26bc4 for TwoPass.lean and TwoPassCode.lean. Those are the files that those rows built. The files of this row are the five hashes of PREDICTIONS-CARES-COMMENTS.
