# PREDICTIONS-CARES-COMMENTS: comments and docstrings of five Lean files change, and no statement and no proof (row 1154); pinned BEFORE the build

2026-12-22, the 361st vir head, on fe818714. Two non-author reads of rows 1149 to 1151 (row 1152) found sentences in Lean comments that say more than the theorems under them, or less. Row 1152 took the findings on the pages and left the Lean files, because a change in a Lean file is a build. This is that build. **Nothing here was elaborated before this pin.**

## What changes

Twenty replacements, each at exactly one place: seventeen in five Lean files (six of them through the two generators), one line each, and three in two tools. The diff of this commit has each one whole.

| file | lines changed | in the header comment | in a docstring |
|---|---|---|---|
| Brownfield/S2B/TwoPass.lean | 5 | `codes_apart` gets its premise (a table of instruction lengths of at most 15) | |
| Brownfield/S2B/TwoPassCode.lean (GENERATED: tools/mk_two_pass_code.py) | 2, 4, 5, 6, 125 | the title, `_range` and `codes_apart` get the premise; "all three codes end under" becomes "no instruction of the three codes STARTS above 0x2000C0000000 … no theorem here says where a code ends"; "a number that it is under" becomes "that it is not over" | 125, `codes_apart`: the premise; "ends" becomes "starts" |
| Brownfield/S2B/TwoPassImage.lean (GENERATED: tools/mk_two_pass_image.py) | 2 | the title gets "ON THE PREMISES OF `two_pass_frame`" | |
| Brownfield/S2B/CallerImage.lean | 5, 7, 22 | `ret_canonical` and `caller_called_img` get their premises (the lengths; l of at most 2^20 cells); the call's reach | 22, `AH`: "which ends at most" becomes "no instruction of which starts more than" |
| Brownfield/S2B/OneRun.lean | 2, 6, 8, 10, 31, 129, 162 | the count is the lowering WITHOUT checks in both images; M is from 1 to 2^20; the image holds no call of the count; the call's reach | 31, `retA`: the 5 is the model's length of a call; 129, `one_run_u`: M from 1 to 2^20; 162, `one_run_c`: not "THE SAME RUN" but the run of the other image, with its own n1 and n2 |

**The call's reach** is the limit that a reader found on row 1151: the model's call is five bytes and asks only a canonical target; `AH` is 3.5 GiB above the writer's base, and a call of five bytes reaches 2 GiB. The theorems stand as theorems of the model. Row 1155 prices a caller within reach.

The tools: tools/own_axiom_lines_two_pass.py names itself by its own name and reads nine modules (CallerImage from bf-1547 and OneRun from bf-1549 are new in its list); tools/caller_image_sites.py names itself by its own name; the two generators carry the new texts. tools/comments_only.py is new.

## The decision on the docstrings, taken before this pin

A block comment is not in a module's output; a docstring is. Row 1149's build (bf-1546) changed two header comments, and lake built those two modules and replayed their five importers. So header comments alone would cost five builds here and four replays. **Five lines of docstrings change as well**, because the docstring of `codes_apart` is the headline that stands nearest to the theorem, and it had neither the premise nor the right word for the bound. The price is in CO3.

## Checked before the build

- `python3 -I -B tools/comments_only.py fe818714 <the five files>`: five EQUAL, each with the number of lines that it had (232, 142, 243, 162, 265); the changed lines are those of the table. The tool drops every character inside a block comment, a docstring or a line comment from both texts and compares what is left, byte for byte. `--selftest`: a change in a statement DIFFERENT, a change in a string DIFFERENT, three changes in comments EQUAL. Its limits are in its header: it reads text and not Lean, and it knows no character literal.
- The generators: tools/mk_two_pass_code.py's output is the file as it will be built (it differs from the committed one in the five lines of the table); tools/mk_two_pass_image.py's module differs in line 2 alone, and the reds file that it also writes is byte-equal to attempts/TwoPassImageReds.lean. `python3 -I tools/check_generated.py`: rc 0.
- sha256/16 of the five as they will be built: TwoPass 5f3b1cbc1d83460c, TwoPassCode c155ea729c63b3fb, TwoPassImage b4a66331477be255, CallerImage 8e8487f5425bf971, OneRun 4bace2cea2d49582. Earlier pins name earlier hashes of four of these files; they are the files of those pins.

## The predictions

| | Prediction |
|---|---|
| CO1 | ONE build with two targets, `Brownfield.S2B.OneRun` and `Brownfield.S2B.TwoPassImageOnly` (between them they import each of the nine modules of the table below): `saltbuild EXIT=0`, 0 errors counted in both of Lean's orders. |
| CO2 | **The same own axiom lines.** For each of the nine modules, the lines of the new log that begin `info: Brownfield/S2B/<module>.lean:` and print axioms are byte-equal, in order, to those of the module's green log: 69 lines in all, nine EQUAL, none DIFFERENT. Byte-equal includes the line numbers. |
| CO3 | **Seven `Built` lines among the nine, two `Replayed`.** Built: TwoPass, TwoPassCode, TwoPassImage, CallerImage, OneRun (their own text changed), TwoPassCodeAt and TwoPassImageOnly (their text did not: the output of TwoPassCode changes with its docstring, and they import it, the second through TwoPassImage and TwoPassCodeAt). Replayed: TwoPassFrame and CallerCode (of the five they reach TwoPass alone, whose change is in its header comment). **The less sure one is TwoPassImageOnly:** its own text is unchanged and so is everything outside the header comment of its one import. It is built only if lake's trace of a module takes in the outputs of ALL the modules that it reaches, which is how I read the toolchain's own source (Lake/Build/Module.lean of v4.32.0-rc1: an import's trace of what it reaches is mixed into the importer's). If lake looks at direct imports only, it is replayed, and six are built. |
| CO4 | Of the 69 lines, 62 are then printed by Lean in this run (the seven built modules: 4, 4, 12, 15, 6, 9, 12) and 7 are lake's copies of stored lines (TwoPassFrame 3, CallerCode 4): for those seven lines EQUAL compares a copy with its origin. |
| CO5 | Against fe818714, this pin and its score together: `M` the five Lean files and the four tools; `A` tools/comments_only.py, the two pages and one log. No file under `attempts/` changes. |

| module | its green log | own axiom lines | sha256/16 of those lines |
|---|---|---|---|
| TwoPass | bf-1529 | 4 | 89e0b5bbc5165280 |
| TwoPassCode | bf-1530 | 4 | 7f0af01ab6185315 |
| TwoPassFrame | bf-1533 | 3 | 7eb878436a76ec50 |
| TwoPassCodeAt | bf-1535 | 12 | 88f13c7e3ffb18cf |
| TwoPassImage | bf-1537 | 15 | 5afca8551d2f0584 |
| TwoPassImageOnly | bf-1539 | 6 | 4b43f58c5e1659d4 |
| CallerCode | bf-1543 | 4 | 1c9ff5b51dcd0f8e |
| CallerImage | bf-1547 | 9 | 6d9afef365354b70 |
| OneRun | bf-1549 | 12 | ff06f7f6b9a47653 |

The table and the comparison are tools/own_axiom_lines_two_pass.py (`python3 -I tools/own_axiom_lines_two_pass.py logs [NEWLOG]`); the first seven rows are row 1149's pin, unchanged. It was shown able to say DIFFERENT at that pin (two plants) and by a non-author (three plants). With its two new rows, before this build: with bf-1547 as the new log (a build of CallerImage) it reads seven EQUAL and two DIFFERENT, TwoPassImageOnly and OneRun, the two modules that this log does not hold.

## What this build does not do

- **The reds are not run again.** Nine files under `attempts/` import one of the nine modules (TwoPassReds, CallerCodeReds, CallerCodeProbe, TwoPassFrameReds, TwoPassCodeAtReds, TwoPassImageReds, TwoPassImageOnlyReds, CallerImageReds, OneRunReds). No file here changes its number of lines and no statement changes, so no pinned site moves; each red's record is of the commit that scored it.
- It checks no sentence. That a new comment is true of its theorem is a reader's judgement; the build shows only that the files still elaborate and that the axioms are what they were.
- CO2 cannot see a docstring: a docstring is in no axiom line. That the five docstring lines are in the built files rests on the files' hashes above.

## What would show this wrong

A `DIFFERENT` in CO2. An error in a file whose text outside comments is byte-equal to a green one. A `Built` line for TwoPassFrame or CallerCode (then a header comment changes a module's output, against bf-1546). A `Replayed` line for TwoPassCodeAt (then a docstring is not in what an importer's trace takes in).
