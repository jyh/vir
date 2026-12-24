# PREDICTIONS-PUBLIC-TEXT-REBUILD: the library modules whose text was reworded for publication are built from the published text (row 1166); pinned BEFORE the builds

2026-12-24, the 368th vir head, on the tree of the layer's second landing (the second part merged with master), before that landing is public. This page and its tool are the only files added.

**The gap this closes, and how far.** The history of this layer was reworded for publication in two parts. The rewording changed the text of Lean files, and no Lean file was built after it: every log under `logs/` was made from the old text (the header of `SHA256-MAP-2.tsv` says so). In each changed file the change is inside the opening block comment, a plain `/- -/`, and the number of lines is the same; that was shown at the rewrite, on both texts. So a build from the published text should give the same theorems on the same axioms. This row runs that build for the **modules of the library** and compares.

It does **not** reach the 68 reworded files under `attempts/` and the one under `s4/`: they are not modules of the library; each is checked by a run of its own file, and none of those runs is made again here. It does not show that an old text and a published text differ only in a comment: a reader of this tree does not have the old text.

## What is built, and how the lists are made

`tools/public_text_rebuild.py` (new, in this pin) makes every list from this tree; its `list` mode prints them.

- **63 changed modules.** `SHA256-MAP-2.tsv` names 132 paths; 63 are under `Brownfield/`. For each, the file in this tree has the `new sha256` of one of its rows (the tool refuses otherwise).
- **One more, typed in the tool: `K7.TimeSim`** (`../k7/K7/TimeSim.lean`, the root of this project's second library). An earlier landing reworded one line of its opening comment, and the build tree held its old text too. This layer's map does not list it.
- **188 modules that import a changed one or `K7.TimeSim`**, directly or through other modules, and are not changed themselves (read from the `import` lines under `Brownfield/`). `Brownfield.StepsMop` is the one module that imports `K7.TimeSim` directly.
- **The lake file** of this project changed in one comment line too.

**Checked before the builds (no Lean):** each of the 63 files and `K7/TimeSim.lean` opens with a plain `/-`. `python3 -I -B tools/public_text_rebuild.py expect logs 1555`: of the 251 modules (63 + 188), 227 have a green log that prints an axiom line of theirs, 872 lines in all; 24 have none (they print no axioms). Each of the tool's three judging modes says NOT ok of an old log (`logs/bf-1552.log`: rc 1, rc 1, rc 1). By the times of their last `Built` lines in the logs, the 63 are about a quarter of an hour of building.

## The three builds, in this order, each with its stop

| | Prediction |
|---|---|
| RB0 | **The first canary** (`bf-1555`), one target, `Brownfield.AdlerSpec`, an unchanged module with no module of this library under it: `saltbuild EXIT=0` and **no `Built` line in the whole log**. It asks one thing: does the changed comment line of the lake file make lake build modules again? **Stop:** if any `Built` line is there, nothing else is built and the row is priced again. |
| RB0b | **The second canary** (`bf-1556`), one target, `Brownfield.StepsMop`: `saltbuild EXIT=0`; **exactly one `Built` line, `K7.TimeSim`**; `Brownfield.StepsMop` is `Replayed`. The rule is the one that rows 1154 and 1159 measured: a change inside a header comment builds its own module alone, because what the module gives its importers is unchanged. **Stop:** if `Brownfield.StepsMop` is built, 188 modules would follow; nothing else is built and the row is priced again. |
| RB1 | **The build** (`bf-1557`), 251 targets (the 63 and the 188): `saltbuild EXIT=0`, 0 errors counted in both of Lean's orders, the build completes. |
| RB2 | **Exactly 63 `Built` lines in the whole log, the 63 changed modules, once each.** None of the 188 importing modules is built. |
| RB3 | **The same own axiom lines.** For each of the 227 modules, the lines of the new log that begin `info: <its path>:` and print axioms are byte-equal, in order and with their continuation lines, to those of the module's last green log: 872 lines, 227 EQUAL, none DIFFERENT. The 24 others print no axiom line. Byte-equal includes the line numbers. `python3 -I -B tools/public_text_rebuild.py score logs logs/bf-1557.log` ends rc 0, and its `selftest` refuses five wrong copies of the log. |
| RB4 | By this row's commits: `A` this page, its results, the tool and three logs. No Lean file changes, no generated file changes. |

**The parts I am less sure of.** (1) RB0: that lake reads the lake file's text only to configure, and no module's stored trace depends on it. I have not seen it measured in this tree. (2) RB2 for a changed module whose own importers are also changed: both are built whatever the rule says, so those pairs test nothing. (3) RB3 compares with "the last green log that prints a line of the module"; if a module was last built in a run that failed elsewhere, its newest lines are in no green log and the comparison is with an older text. A DIFFERENT would be read against the logs before it is called a finding. (4) Whether a module that is neither built nor has a stored message appears in the log at all: for such a module "not built" rests on the absence of a `Built` line and on the header's list of targets.

**What a failure would mean.** RB1 or RB3 red: a published Lean file does not elaborate as its old text did, and the tree says something of a theorem that no build supports; that would be reported at once. RB0, RB0b or RB2 red with RB1 and RB3 green: the rule about header comments is narrower than rows 1154 and 1159 took it to be, and the cost of a reworded comment is more builds, not a wrong theorem.

All three builds run at the second priority of the build queue.
