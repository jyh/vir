# RESULTS-CARES-COMMENTS: seventeen lines of comments and docstrings in five Lean files changed, the files still elaborate, and the own axiom lines of nine modules are what they were (row 1154)

Scored 2026-12-22 by the 361st vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-COMMENTS (0b522eb8, committed 23:40:00; the build's log starts 23:40:06, six seconds later). One Lean run, bf-1551, 158.8 s by its own stamps. The five Lean files at the score are the pin's, byte for byte (`git diff --quiet 0b522eb8 -- Brownfield attempts`, rc 0; the five hashes of the pin).

**What this page says, and on what.** No statement and no proof of the five files changed: that is tools/comments_only.py at the pin (five EQUAL outside comments, the numbers of lines unchanged), not this build. The build shows that the nine modules which hold or import the five still elaborate without an error, and that each prints the axiom lines that its green log has. **Whether a new comment is true of its theorem is not checked by any of this**: the new sentences were written from two non-author reads and read by their author alone.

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

- **No sentence is checked.** See above. A read of the seventeen new lines by someone who did not write them is owed, with the cross-read by a model of another provider that rows 1135 to 1152 already wait for.
- **The reds were not run again.** Nine files under `attempts/` import one of the nine modules. No file changed its number of lines and no text outside comments changed, so no pinned site moves; each red's record is of the commit that scored it. The same was true of row 1149's build (seven reds then), and no page said so.
- **CO2 cannot see a docstring.** That the five docstring lines are in the built modules rests on the files' hashes and on CO3 (the importers were built again).
- **tools/comments_only.py reads text, not Lean,** and knows no character literal; its selftest has three plants. It was not read by anyone but its author.
- **Seven of the 69 lines compare a copy with its origin** (CO4).
- **The call's reach is now in the Lean headers and is still a limit of the theorems,** not a repair: at `AH` the caller's call is no call of five bytes. Row 1155 prices a caller within reach.

## The files

Changed: `Brownfield/S2B/TwoPass.lean`, `TwoPassCode.lean` (through `tools/mk_two_pass_code.py`), `TwoPassImage.lean` (through `tools/mk_two_pass_image.py`), `CallerImage.lean`, `OneRun.lean`; `tools/own_axiom_lines_two_pass.py` (nine modules; its own name), `tools/caller_image_sites.py` (its own name). New: `tools/comments_only.py`, the two pages, `logs/bf-1551.log` (sha256/16 61c34d9e8e6cf192). `python3 -I tools/check_generated.py`: rc 0 at the pin.
