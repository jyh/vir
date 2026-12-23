# PREDICTIONS-CARES-COMMENTS-2: nine lines of comments and docstrings in six Lean files change, and no statement and no proof (row 1159); pinned BEFORE the build

2026-12-23, the 363rd vir head, on 7f992bd9. A non-author read of row 1154's seventeen comment lines (row 1156) found five places in Lean files where a comment still says more than the theorems under it, or uses the wrong word. Row 1156 took its findings on the pages and left these, because a change in a Lean file is a build. This is the pin of that build. **Nothing here was elaborated before this pin, and nothing could be:** no Lean build may start on this machine while its disk is short (the fleet's hold since 00:00 on 12-23).

**THE SECOND PIN (the same day and head, on ff1bd3e9, still before any build; the counts, hashes and predictions of this page are the second pin's).** A second reader who wrote none of it read the first pin and built nothing: 1 HIGH, 1 MEDIUM, 6 LOW. The seven sentences are true as written, it says, and CP3's six and three agree with the import lines. What it found, and what this pin does with it:
- **The HIGH: the first pin's CP5 was false at its own commit.** That commit also put one sentence on row 1157's page (the order of the builds), and CP5's list of files did not name the page. CP5 is written again below, by commits and not by a range.
- **The MEDIUM: `RanKv.lean` line 2 has the omission that this row cures in `TwoPass.lean` line 2** (its list of `kv_ran`'s premises had neither the table of lengths nor the canonical return address). Taken here: a tenth module, built for its header. CP2, CP3 and CP4 are written again with it.
- **Three more places:** `TwoPassImage.lean` 95 gets the premise on the table that this row gave `CallerImage.lean` (the first pin left it out); `CallerImage.lean` 17, a heading, had the same flat phrase as lines 7 and 22; `OneRun.lean` 31 named `S3.AI.size` alone, and the 5 in a return address is the `len` that `S3.AI.toInstr` gives.
- **Copies:** the first pin said that the other copies of the old sentences are on row 1154's two pages. There were three more; they are in the paragraph on copies below.

## What changes

Nine replacements, each at exactly one place of a Lean file, one line each; two of them go through a generator, which changes in the same line. The diffs of the two pin commits have each one whole.

| file | line | header comment, heading or docstring | what the line gets |
|---|---|---|---|
| Brownfield/S2B/RanKv.lean | 2 | header | the list of `kv_ran`'s premises gets the table of instruction lengths from 1 to 15 and the canonical return address; the theorem has both (second pin) |
| Brownfield/S2B/TwoPass.lean | 2 | header | the list of `two_pass`'s premises had neither the table of instruction lengths from 1 to 15, nor M (from 1 to 2^20 cells), nor the two canonical return addresses; the theorem has all of them (the first read's MEDIUM: an OLD sentence, not one of row 1154's) |
| Brownfield/S2B/CallerImage.lean | 7 | header | "above the count's code" gets its premise: for a table of lengths of at most 15 (`PKr_range`) |
| Brownfield/S2B/CallerImage.lean | 17 | heading of section 1 | the same premise (second pin) |
| Brownfield/S2B/CallerImage.lean | 22 | docstring of `AH` | the same premise on "no instruction of which starts more than 2^30 above 0x200080000000" |
| Brownfield/S2B/OneRun.lean | 8 | header | "the image holds no call of the count" was flat and had two readings (the count's own code holds calls). Now: that no instruction of the image calls the count's base is READ FROM THE DEFINITIONS and is no theorem |
| Brownfield/S2B/OneRun.lean | 31 | docstring of `retA` | "the model's length of a call" becomes "the assembler's length of a call: `S3.AI.size`, and the `len` that `S3.AI.toInstr` gives the model's instruction" (the second half in the second pin): in the model an instruction's length is a field that its maker supplies |
| Brownfield/S2B/TwoPassImage.lean (GENERATED: tools/mk_two_pass_image.py) | 95 | docstring of `count_not_at` | "(where the writers end …)" becomes "(above which, for such a table, no instruction of a writer starts …)", and the sentence gets "For a table of lengths of at most 15" (second pin): the `_range` theorems bound where an instruction starts, and they and `count_not_at` have that premise |
| Brownfield/S2B/CallerCode.lean (GENERATED: tools/mk_caller_code.py) | 250 | docstring of `caller_called` | "(the call is 5 bytes in the model)" becomes "(the assembler gives the call 5 bytes)" |

One sentence of a results page changes with them, where it stood: RESULTS-CARES-ONE-RUN line 36 said "The model's call is 5 bytes long"; it says now that the assembler gives the call 5 bytes and that the model's call asks only a canonical target.

**The copies of the old sentences that stay, and why.** (1) `attempts/CallerCodeReds.lean` holds the docstring of `caller_called` twice (lines 247 and 542, in its two mutants) with "the call is 5 bytes in the model". That file is the one that its audit ran on (bf-1544) and its hash is cited by its pin; it is not written again. So from the first pin's commit on the reds that tools/mk_caller_code.py writes differ from the committed reds in those two lines and in no other, and the tool's header says so. (2) PREDICTIONS-CARES-CALLER-IMAGE line 9, "(it ends at most 2^30 above 0x200080000000)": a pin, not edited; read "no instruction of it starts more than", as row 1154's results page says. (3) The two pages of row 1154 record what that row wrote and what its reader said of it. The search behind this list is the second reader's (48 phrases, line by line, case ignored, the logs left out) and mine before it: a wording that neither thought of is not found.

## Checked before the build (no Lean)

- `python3 -I -B tools/comments_only.py 7f992bd9 <the six files>`: six EQUAL, each with the number of lines that it had (RanKv 225, TwoPass 232, TwoPassImage 243, CallerCode 309, CallerImage 162, OneRun 265); the changed lines are those of the table. The tool drops every character inside a block comment, a docstring or a line comment from both texts and compares the rest byte for byte; it reads text and not Lean (its limits are in its header, and since row 1159's tool half it refuses the shapes that it would misread).
- The generators, each run at 7f992bd9 and again after its change: at 7f992bd9 both write their committed files byte for byte (TwoPassImage.lean and its reds; CallerCode.lean, its reds and its probe). After the changes tools/mk_two_pass_image.py's module differs in line 95 alone and its reds are byte-equal still; tools/mk_caller_code.py's module differs in line 250 alone, its probe is byte-equal, and its reds differ in the two lines named above. tools/mk_count_frame.py reads `RanKv.lean`; after the change of line 2 it writes its four committed files byte for byte.
- **Three of the six files are sources of tools/mk_caller_near.py (row 1157).** None of the nine lines is in a region that it cuts: `python3 -I tools/mk_caller_near.py . --check` reads rc 0 after the changes, three EQUAL. `python3 -I tools/check_generated.py`: rc 0 (it reaches mk_caller_near's compare mode; it does not reach the three older generators, which have none).
- sha256/16 of the six as they will be built: RanKv fe0562f485d8514d, TwoPass cb8c2a44ab686f0e, TwoPassImage c9db32ed4280166a, CallerCode 14a42c0333ae2fcb, CallerImage 63f82664dbfa15a4, OneRun 78eb52a641d15ba0. Earlier pins name earlier hashes of these files; they are the files of those pins.
- tools/own_axiom_lines_two_pass.py has a tenth row, `RanKv` from bf-1527 (4 lines; 73 in all). With bf-1551 as the new log, which holds all ten (seven built there, three replayed, `RanKv` among these), it reads ten EQUAL and rc 0; with bf-1547, a build of `CallerImage` alone, rc 1.

## The order of the two waiting builds

Row 1157's two new modules (`CallerNear`, `OneRunNear`) are pinned and not built, and `CallerNear` imports `CallerImage`. **This row's build runs FIRST.** Then row 1157's run finds every import current and elaborates its two modules alone, as its NR5 says. In the other order row 1157's run would build `RanKv`, `TwoPass`, `TwoPassImage`, `CallerCode` and `CallerImage` too, because of this row's lines: that would be this row's doing and no finding about row 1157's text. This row's build does not name the two new modules as targets and does not build them.

## The predictions

| | Prediction |
|---|---|
| CP1 | ONE build with two targets, `Brownfield.S2B.OneRun` and `Brownfield.S2B.TwoPassImageOnly` (between them they import each of the ten modules of the table below): `saltbuild EXIT=0`, 0 errors counted in both of Lean's orders. |
| CP2 | **The same own axiom lines.** For each of the ten modules, the lines of the new log that begin `info: Brownfield/S2B/<module>.lean:` and print axioms are byte-equal, in order, to those of the module's green log: 73 lines in all, ten EQUAL, none DIFFERENT (`python3 -I tools/own_axiom_lines_two_pass.py logs NEWLOG` ends rc 0). Byte-equal includes the line numbers: no file changes its number of lines. |
| CP3 | **Seven `Built` lines among the ten, three `Replayed`**, by the rule that row 1154's build measured (a header comment builds its own module alone; a docstring line builds every module that reaches it through imports). Built: `RanKv` and `TwoPass` (each its header alone), `TwoPassImage`, `CallerCode`, `CallerImage`, `OneRun` (a docstring or a heading of their own, and the last two also reach one) and `TwoPassImageOnly` (its text is unchanged; it imports `TwoPassImage`). Replayed: `TwoPassCode` (of the six it reaches `RanKv` alone, whose change is in its header comment), `TwoPassCodeAt` (it imports `TwoPassCode` alone) and `TwoPassFrame` (of the six it reaches `RanKv` and `TwoPass`, header comments both). **The less sure ones:** that a heading (`/-! … -/`, `CallerImage.lean` 17) counts as a docstring does not matter here, because that module is built for line 22; and the rule is one run on one toolchain, with one earlier run for its header half. Other modules that import `RanKv` and stand under the two targets (`RanKvFrame` is one) are replayed by the same rule. |
| CP4 | Of the 73 lines, 54 are then printed by Lean in this run (the seven built modules: 4, 4, 15, 4, 9, 12, 6) and 19 are lake's copies of stored lines (`TwoPassCode` 4, `TwoPassCodeAt` 12, `TwoPassFrame` 3): for those 19 EQUAL compares a copy with its origin. |
| CP5 | **By this row's commits (the two pins and the score), not by a range,** since row 1157's commits stand between them. `M`: the six Lean files of the table; tools/mk_two_pass_image.py, tools/mk_caller_code.py and tools/own_axiom_lines_two_pass.py; PREDICTIONS-CARES-NEAR (one sentence in NR5, the order of the builds, in the first pin) and RESULTS-CARES-ONE-RUN (the one sentence above). `A`: this page, its results and one log. No file under `attempts/` changes. `Brownfield/S2B/CallerNear.lean`, `Brownfield/S2B/OneRunNear.lean` and `attempts/NearReds.lean` are not changed by this row (the compare mode above). |

| module | its green log | own axiom lines | built or replayed here |
|---|---|---|---|
| RanKv | bf-1527 | 4 | Built |
| TwoPass | bf-1529 | 4 | Built |
| TwoPassCode | bf-1530 | 4 | Replayed |
| TwoPassFrame | bf-1533 | 3 | Replayed |
| TwoPassCodeAt | bf-1535 | 12 | Replayed |
| TwoPassImage | bf-1537 | 15 | Built |
| TwoPassImageOnly | bf-1539 | 6 | Built |
| CallerCode | bf-1543 | 4 | Built |
| CallerImage | bf-1547 | 9 | Built |
| OneRun | bf-1549 | 12 | Built |

The first three columns are printed by `python3 -I tools/own_axiom_lines_two_pass.py logs`; its hashes of the lines of the nine older rows are on row 1154's page and are the same.

**What would show it wrong:** an error; an axiom line that differs, in its text or its line number; a module of the ten built or replayed against CP3; an eleventh module of `Brownfield/S2B` built; a file changed by this row beyond CP5.

## What this build does not do

- **It checks no sentence.** That a new comment is true of its theorem is a reader's judgement. The first pin's seven lines were read once by a non-author, who found them true as written and found the faults named at the top. The second pin's two new lines (`RanKv.lean` 2, `CallerImage.lean` 17) and its two changed ones (`TwoPassImage.lean` 95, `OneRun.lean` 31) are read by their author alone.
- **Premise lists of other modules were not all read.** The second reader looked at twelve modules of `Brownfield/S2B` for a list headed "ON ITS PREMISES" (the ten here, `RanKvFrame`, `CaresOwnOnly`); the other modules under `OneRun` were not looked at.
- **The reds are not run again.** No file here changes its number of lines and no statement changes, so no pinned site moves; each red's record is of the commit that scored it.
- CP2 cannot see a docstring: a docstring is in no axiom line. That the docstring lines are in the built files rests on the files' hashes above.
- It says nothing of row 1157's two modules, which wait for their own run.
