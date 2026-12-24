# RESULTS-CARES-COMMENTS-2: nine lines of comments and docstrings in six Lean files changed, the seven modules that were built elaborate without an error, and the own axiom lines of ten modules are what they were (row 1159)

Scored 2026-12-23 by the 367th vir head, on local branch `brownfield-p1dom` at 4e22b0e8, against PREDICTIONS-CARES-COMMENTS-2 (its second pin, b5adebff, committed 01:41:56 -0800; the build's log starts 12:19:09 by its own stamp, after the disk hold of that day was lifted). One Lean run, bf-1552, 39.6 s by its own stamps. The six Lean files at the build are the second pin's, byte for byte: the six hashes of the pin, computed again at the score, and `git diff --quiet b5adebff HEAD` on the six, rc 0. Two commits of other rows stand between the pin and the build (row 1157's third pin and row 1142's page); under `Brownfield/` and `attempts/` they change row 1157's two modules and nothing else.

**What this page says, and on what.** No statement and no proof of the six files changed: that is tools/comments_only.py at the pin (six EQUAL outside comments, the numbers of lines unchanged), not this build. The build shows that the seven modules which it built elaborate without an error (three of the ten were replayed), and that each of the ten prints the axiom lines that its green log has. **Whether a new comment is true of its theorem is not checked by any of this.**

| | Prediction | Measured (bf-1552) | |
|---|---|---|---|
| CP1 | one build of `Brownfield.S2B.OneRun` and `Brownfield.S2B.TwoPassImageOnly`: `saltbuild EXIT=0`, 0 errors in both of Lean's orders | `saltbuild EXIT=0`, one EXIT line; `COUNTS err=0`; 0 and 0 errors in the two orders, and the word `error` occurs in 0 lines of the log | **HOLDS** |
| CP2 | the 73 own axiom lines of the ten modules byte-equal, in order, to those of their green logs | ten of ten EQUAL, 73 lines (`python3 -I -B tools/own_axiom_lines_two_pass.py logs logs/bf-1552.log`: "modules DIFFERENT: 0", rc 0) | **HOLDS** |
| CP3 | seven `Built` among the ten (RanKv, TwoPass, TwoPassImage, TwoPassImageOnly, CallerCode, CallerImage, OneRun), three `Replayed` (TwoPassCode, TwoPassCodeAt, TwoPassFrame); no eleventh module of `Brownfield/S2B` built | those seven `Built` (15 s, 6.4 s, 4.6 s, 3.4 s, 4.4 s, 3.6 s, 5.2 s) and those three `Replayed`; in the whole log 7 `Built` lines and 215 `Replayed`, so no other module was built; `RanKvFrame`, which the pin names as an importer of `RanKv`, is `Replayed` | **HOLDS** |
| CP4 | 54 of the 73 lines printed by Lean in this run, 19 lake's copies | follows from CP3 and the table of the pin: 4 + 4 + 15 + 4 + 9 + 12 + 6 = 54 from the seven built modules; TwoPassCode 4, TwoPassCodeAt 12 and TwoPassFrame 3 are copies of stored lines | **HOLDS** |
| CP5 | by this row's commits: `M` the six Lean files, three tools, PREDICTIONS-CARES-NEAR and RESULTS-CARES-ONE-RUN; `A` the pin's page, its results and one log; nothing under `attempts/` | `git show --name-status` of the two pins (ff1bd3e9, b5adebff): 11 distinct paths `M` (those), 1 `A` (the pin's page); the score's commit adds this page and `logs/bf-1552.log` and changes no file | **HOLDS** |

## What the build adds to what was known of lake

- **The rule that row 1154's build measured held a second time, and on a module with many importers.** `RanKv`'s change is one line of its header comment: it was built, and every module that imports it and has no change of its own was replayed (`RanKvFrame`, `TwoPassCode` and, through it, `TwoPassCodeAt`). `TwoPassFrame` reaches two changed headers (`RanKv`, `TwoPass`) and was replayed. `TwoPassImageOnly` has the text that it had and was built: it imports `TwoPassImage`, whose change is a docstring line.
- This is two runs of one toolchain (v4.32.0-rc1). It fits the reading of the toolchain's source in row 1154's pin and proves no rule.
- Warnings: for each of the ten modules the number of `warning:` lines that name its file is the number in its green log (TwoPassImageOnly 1, CallerCode 4, the other eight 0). `sorry`, `timeout` and `heartbeat` occur 0 times in the log in any case (the same search reads 215 for `Replayed`).

## Limits

- **No sentence is checked by the build.** The first pin's seven lines were read once by a non-author, who found them true as written and found the HIGH and the MEDIUM that the second pin took. The second pin's two new lines (`RanKv.lean` 2, `CallerImage.lean` 17) and its two changed ones (`TwoPassImage.lean` 95, `OneRun.lean` 31) are read by their author alone. The cross-read by a model of another provider is still owed.
- **Premise lists of other modules were not all read** (the pin says which twelve were looked at).
- **The reds were not run again.** No file changed its number of lines and no text outside comments changed, so no pinned site moves; each red's record is of the commit that scored it.
- **CP2 cannot see a docstring.** That the docstring lines are in the built modules rests on the files' hashes and on CP3 (the modules that hold them, and `TwoPassImageOnly` behind one of them, were built again).
- **19 of the 73 lines compare a copy with its origin** (CP4).
- **The old sentences have copies that stay,** and the pin lists them with the reason for each: the two docstring lines of `attempts/CallerCodeReds.lean`, one line of an older pin, and the two pages of row 1154. Row 1154's results page still lists five of these nine places as waiting for a build; it is the record of its row and is not edited here. They are built now.
- **The build ran ten and a half hours after its pin,** because no Lean build could start on this machine in between. Nothing of this row was elaborated before the pin or between the pin and this run: bf-1552 is the first log after bf-1551.

## The files

New: this page and `logs/bf-1552.log` (sha256/16 94996122122f46f2; no home path in it). The six Lean files as built: RanKv fe0562f485d8514d, TwoPass cb8c2a44ab686f0e, TwoPassImage c9db32ed4280166a, CallerCode 14a42c0333ae2fcb, CallerImage 63f82664dbfa15a4, OneRun 78eb52a641d15ba0 (sha256/16, the pin's). Earlier pages name earlier hashes of these files; those are the files that those rows built.
