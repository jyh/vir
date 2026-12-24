# RESULTS-PUBLIC-TEXT-REBUILD: the 63 reworded library modules build from the published text with the same axiom lines; two predictions of the first pin are false, by its own list of targets (row 1166)

2026-12-24, the 368th vir head. The predictions are in PREDICTIONS-PUBLIC-TEXT-REBUILD.md: the first pin before any build, the second pin after three builds and before the fourth. Four Lean runs, all at the second priority of the build queue. **The premise of every line below: the library modules under `Brownfield/` and `K7.TimeSim`. The 68 reworded files under `attempts/` and the one under `s4/` were not run again.**

## The score

| | pinned | read | |
|---|---|---|---|
| RB0 | `bf-1555`, one unchanged target: EXIT=0 and no `Built` line | EXIT=0, 2 jobs, no `Built` line (`canary` mode rc 0) | HOLDS |
| RB0b | `bf-1556`: EXIT=0; one `Built` line, `K7.TimeSim`; `Brownfield.StepsMop` Replayed | EXIT=0; `Built K7.TimeSim` alone; `Brownfield.StepsMop` Replayed (`canary2` mode rc 0) | HOLDS |
| RB1 | `bf-1557`, 251 targets: EXIT=0, 0 errors | **EXIT=1, 9 error lines**, all in three files that are reds by design, at the lines and columns of their own earlier logs: `Brownfield/S2B/X86SvStepsZCtl.lean` 2 (as `bf-1314`), `Brownfield/WrapWitReds.lean` 3 (as `bf-1190`), `Brownfield/WrapReds.lean` 4 (as `bf-1191`) | **FALSE as pinned** |
| RB2 | exactly 63 `Built` lines, the changed modules | **73**: all 63 changed modules, and ten modules that no earlier log has a `Built` line for (four closed calls and six controls, run until now one file at a time) | **FALSE as pinned** |
| RB3 | 227 modules EQUAL in 872 own axiom lines, none DIFFERENT; the 24 others print none; the selftest refuses five wrong copies | 227 EQUAL, 872 lines, 0 DIFFERENT. **The last two clauses are false or not run:** 7 of the ten new modules print axiom lines (18 lines; no green log could hold them), and the selftest did not run (it needs a log that scores ok) | **HOLDS in its first clause only** |
| RB4 | by the commits: `A` the page, the results, the tool, three logs; no Lean file | four logs, not three (the second pin's build); no Lean file and no generated file changes | HOLDS, with four logs |
| RB5 | (second pin) `bf-1558`, 248 targets: EXIT=0, 0 errors, completes | EXIT=0, 0 error lines, "Build completed successfully (1686 jobs)" | HOLDS |
| RB6 | no `Built` line | 0 `Built` lines, 793 Replayed | HOLDS |
| RB7 | the 227 modules' lines byte-equal to the green logs before `bf-1557`: 872, 0 DIFFERENT | 227 EQUAL, 872 lines, 0 DIFFERENT (`score2` mode rc 0) | HOLDS |

## What this shows, with its premises

- **Each of the 63 library modules whose opening comment was reworded elaborates from the published text without an error**, and for the 61 of them that print axioms, the lines are byte-equal to those of the old text's last green log, line numbers included. `bf-1558` is a log of the published text that ends EXIT=0 and holds those lines.
- **A reworded header comment built its own module and no module that imports it**, for every importing module that an earlier log had built: 168 of the 188 importing modules have a `Replayed` line in `bf-1557`, ten were built for the first time, three failed as they are meant to, and the other 7 have neither line (`bf-1558` then found them current). This is the rule of rows 1154 and 1159, now on 64 modules; a pair where the importing module is itself changed tests nothing.
- **The lake file's changed comment line built nothing** (RB0, one target).

## What is false, and whose it is

The first pin's targets were "every module under `Brownfield/` that imports a changed one": a list made by exclusion, never checked against what is built as a module. It took in three files of reds and ten files that are run one at a time. I did not look at one name of the 188 before the pin; the tool's own `expect` mode printed "24 with none" and I read that as "they print no axioms". The first `Built` line beyond the 63 came with the build running, and the cause was read from the logs then (no earlier `Built` line for the module).

Nothing here is a finding about the published text. But the count that the first pin gave for the rule ("exactly 63") was wrong, and a reader who had trusted the pin's list would have built reds.

## Limits

- The ten modules built for the first time have, as modules, no earlier log to compare with. Their single-file logs were not compared here.
- "Reds by design" is read from the three files' names, headers and earlier logs (each ends EXIT=1 with the same sites). That each error is the INTENDED one is what their own rows say, not this one.
- RB7 compares lake's stored copies with the old logs; the lines that Lean printed from the published text are in `bf-1557`, which RB3 compared.
- The largest physical footprint of one Lean process in `bf-1557` was 6.07 GB (76 processes watched, none stopped).
- Times by the logs' own stamps, the wait in the queue included: 475.1 s, 141.2 s, 575.3 s, 5.7 s.
