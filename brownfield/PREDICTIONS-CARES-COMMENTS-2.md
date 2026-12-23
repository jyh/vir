# PREDICTIONS-CARES-COMMENTS-2: seven more lines of comments and docstrings in five Lean files change, and no statement and no proof (row 1159); pinned BEFORE the build

2026-12-23, the 363rd vir head, on 7f992bd9. A non-author read of row 1154's seventeen comment lines (row 1156) found five places in Lean files where a comment still says more than the theorems under it, or uses the wrong word. Row 1156 took its findings on the pages and left these, because a change in a Lean file is a build. This is the pin of that build. **Nothing here was elaborated before this pin, and nothing could be:** no Lean build may start on this machine while its disk is short (the fleet's hold since 00:00 on 12-23).

## What changes

Seven replacements, each at exactly one place of a Lean file, one line each; two of them go through the files' generators, which change in the same line. The diff of this commit has each one whole.

| file | line | header comment or docstring | what the line gets |
|---|---|---|---|
| Brownfield/S2B/TwoPass.lean | 2 | header | the list of `two_pass`'s premises had neither the table of instruction lengths from 1 to 15, nor M (from 1 to 2^20 cells), nor the two canonical return addresses; the theorem has all of them (the read's MEDIUM: an OLD sentence, not one of row 1154's) |
| Brownfield/S2B/CallerImage.lean | 7 | header | "above the count's code" gets its premise: for a table of lengths of at most 15 (`PKr_range`) |
| Brownfield/S2B/CallerImage.lean | 22 | docstring of `AH` | the same premise on "no instruction of which starts more than 2^30 above 0x200080000000" |
| Brownfield/S2B/OneRun.lean | 8 | header | "the image holds no call of the count" was flat and had two readings (the count's own code holds calls). Now: that no instruction of the image calls the count's base is READ FROM THE DEFINITIONS and is no theorem |
| Brownfield/S2B/OneRun.lean | 31 | docstring of `retA` | "the model's length of a call" becomes "the assembler's length of a call, `S3.AI.size`": in the model an instruction's length is a field that its maker supplies |
| Brownfield/S2B/TwoPassImage.lean (GENERATED: tools/mk_two_pass_image.py) | 95 | docstring of `count_not_at` | "(where the writers end …)" becomes "(above which no instruction of a writer starts …)": the `_range` theorems bound where an instruction starts |
| Brownfield/S2B/CallerCode.lean (GENERATED: tools/mk_caller_code.py) | 250 | docstring of `caller_called` | "(the call is 5 bytes in the model)" becomes "(the assembler gives the call 5 bytes)" |

**Two copies of an old sentence stay, and are meant to.** `attempts/CallerCodeReds.lean` holds the docstring of `caller_called` twice (lines 247 and 542, in its two mutants) with "the call is 5 bytes in the model". That file is the one that its audit ran on (bf-1544) and its hash is cited by its pin; it is not written again. So from this commit on the reds that tools/mk_caller_code.py writes differ from the committed reds in those two lines and in no other, and the tool's header says so. The other copies of the five old sentences that a search of the tree finds are on the two pages of row 1154, which record what that row wrote and what its reader said of it.

## Checked before the build (no Lean)

- `python3 -I -B tools/comments_only.py 7f992bd9 <the five files>`: five EQUAL, each with the number of lines that it had (TwoPass 232, TwoPassImage 243, CallerCode 309, CallerImage 162, OneRun 265); the changed lines are those of the table. The tool drops every character inside a block comment, a docstring or a line comment from both texts and compares the rest byte for byte; it reads text and not Lean (its limits are in its header, and since row 1159's tool half it refuses the shapes that it would misread).
- The generators, each run at 7f992bd9 and again after its change: at 7f992bd9 both write their committed files byte for byte (TwoPassImage.lean and its reds; CallerCode.lean, its reds and its probe). After the change tools/mk_two_pass_image.py's module differs in line 95 alone and its reds are byte-equal still; tools/mk_caller_code.py's module differs in line 250 alone, its probe is byte-equal, and its reds differ in the two lines named above.
- **Three of the five files are sources of tools/mk_caller_near.py (row 1157).** None of the seven lines is in a region that it cuts: `python3 -I tools/mk_caller_near.py . --check` reads rc 0 after the changes, three EQUAL. `python3 -I tools/check_generated.py`: rc 0 (it reaches mk_caller_near's compare mode; it does not reach the two older generators, which have none).
- sha256/16 of the five as they will be built: TwoPass cb8c2a44ab686f0e, TwoPassImage f59103612b6cc2b8, CallerCode 14a42c0333ae2fcb, CallerImage f2208e0a9c3a011e, OneRun c35a289bc877587a. Earlier pins name earlier hashes of these files; they are the files of those pins.

## The order of the two waiting builds

Row 1157's two new modules (`CallerNear`, `OneRunNear`) are pinned and not built, and `CallerNear` imports `CallerImage`. **This row's build runs FIRST.** Then row 1157's run finds every import current and elaborates its two modules alone, as its NR5 says. In the other order row 1157's run would build `TwoPass`, `TwoPassImage`, `CallerCode` and `CallerImage` too, because of this row's lines: that would be this commit's doing and no finding about row 1157's text. This row's build does not name the two new modules as targets and does not build them.

## The predictions

| | Prediction |
|---|---|
| CP1 | ONE build with two targets, `Brownfield.S2B.OneRun` and `Brownfield.S2B.TwoPassImageOnly` (between them they import each of the nine modules of the table below): `saltbuild EXIT=0`, 0 errors counted in both of Lean's orders. |
| CP2 | **The same own axiom lines.** For each of the nine modules, the lines of the new log that begin `info: Brownfield/S2B/<module>.lean:` and print axioms are byte-equal, in order, to those of the module's green log: 69 lines in all, nine EQUAL, none DIFFERENT (`python3 -I tools/own_axiom_lines_two_pass.py logs NEWLOG` ends rc 0). Byte-equal includes the line numbers: no file changes its number of lines. |
| CP3 | **Six `Built` lines among the nine, three `Replayed`**, by the rule that row 1154's build measured (a header comment builds its own module alone; a docstring line builds every module that reaches it through imports). Built: `TwoPass` (its header), `TwoPassImage`, `CallerCode`, `CallerImage`, `OneRun` (a docstring of their own, and the last two also reach one) and `TwoPassImageOnly` (its text is unchanged; it imports `TwoPassImage`). Replayed: `TwoPassCode` (it reaches none of the five), `TwoPassCodeAt` (it imports `TwoPassCode` alone) and `TwoPassFrame` (of the five it reaches `TwoPass` alone, whose change is in its header comment). The rule is one run on one toolchain, with one earlier run for its header half. |
| CP4 | Of the 69 lines, 50 are then printed by Lean in this run (the six built modules: 4, 15, 4, 9, 12, 6) and 19 are lake's copies of stored lines (`TwoPassCode` 4, `TwoPassCodeAt` 12, `TwoPassFrame` 3): for those 19 EQUAL compares a copy with its origin. |
| CP5 | Against 7f992bd9, this pin and its score together: `M` the five Lean files and the two generators; `A` this page, its results and one log. No file under `attempts/` changes. `Brownfield/S2B/CallerNear.lean`, `Brownfield/S2B/OneRunNear.lean` and `attempts/NearReds.lean` do not change (the compare mode above). |

| module | its green log | own axiom lines | built or replayed here |
|---|---|---|---|
| TwoPass | bf-1529 | 4 | Built |
| TwoPassCode | bf-1530 | 4 | Replayed |
| TwoPassFrame | bf-1533 | 3 | Replayed |
| TwoPassCodeAt | bf-1535 | 12 | Replayed |
| TwoPassImage | bf-1537 | 15 | Built |
| TwoPassImageOnly | bf-1539 | 6 | Built |
| CallerCode | bf-1543 | 4 | Built |
| CallerImage | bf-1547 | 9 | Built |
| OneRun | bf-1549 | 12 | Built |

The first three columns are printed by `python3 -I tools/own_axiom_lines_two_pass.py logs`; its hashes of the lines are on row 1154's page and are the same.

**What would show it wrong:** an error; an axiom line that differs, in its text or its line number; a module of the nine built or replayed against CP3; a tenth module of `Brownfield/S2B` built; a file changed beyond CP5.

## What this build does not do

- **It checks no sentence.** That a new comment is true of its theorem is a reader's judgement. The seven new lines are written by the author of the lines that the reader faulted, and are read by nobody else when this is pinned.
- **The reds are not run again.** No file here changes its number of lines and no statement changes, so no pinned site moves; each red's record is of the commit that scored it.
- CP2 cannot see a docstring: a docstring is in no axiom line. That the four docstring lines are in the built files rests on the files' hashes above.
- It says nothing of row 1157's two modules, which wait for their own run.
