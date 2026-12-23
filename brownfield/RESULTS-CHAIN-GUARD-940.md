# RESULTS-CHAIN-GUARD-940 — a tool that refuses the chain-file line hazard (STATUS-vir row 940)

Scored 2026-12-08 by the 262nd vir head on local branch `brownfield-layer`, against PREDICTIONS-CHAIN-GUARD-940 pinned at
**d91b47a4** before the tool was written. The tool and its home are at **3fb818f5**. No Lean. CG3-CG5 ran in a scratch
detached worktree at the pin, holding the tool as written, and the worktree was removed after.

## Verdict: 5 of 5 HOLD
| id | verdict | measured |
|---|---|---|
| CG1 | HOLDS | `--lines` rc 0: 360 declared stage files, 0 changed since the scored sha 4a9626a6 (the commit that stored `object-NEXT887/row935/regen-935.out`) |
| CG2 | HOLDS | `--regen` rc 0: regen_935's stdout EQUALS `regen-935.out` (3,378 bytes), its two known row927 DIFFERS included (100 s for both arms) |
| CG3 | HOLDS | One new line after `RESULTS-DN-0A.md`:1 (30 → 31 lines). `--lines` rc 1: `LINES CHANGED RESULTS-DN-0A.md: 30 at 4a9626a6, 31 now (+1)`, the only file named. `--regen` rc 1, the one new DIFFERS `row925/census-925.out`. `regen_935.sh` itself on that tree: `regen_935: rc 0`, with 3 DIFFERS lines (the known pair and census-925): the hazard, reproduced |
| CG4 | HOLDS | The same words appended to line 1 (30 lines; numstat 1 1): `--lines` rc 0, `--regen` rc 0 (EQUALS) |
| CG5 | HOLDS | Restored: `--lines` rc 0, `--regen` rc 0 |

## The home, and one departure from the pin's wording
The pin named `tools/chain_logs.py`'s docstring as the place the next editor meets the guard. **Measured, that place is itself
guarded:** `chain_logs.py --help` prints the docstring, and `object-NEXT887/row927/help.out` is a stored run's output (it is
one of the known row927 pair). A docstring line moves that pair's stored diff, so `--regen` reads rc 1 on it. The same words
as a comment block directly above `CHAINS = [`, the list a chain editor edits, read `--regen` rc 0, and that is what 3fb818f5
carries. The tool's own docstring opens with the instruction. So a reader meets the guard in two places: at the list that
declares the stage files, and in the tool.

## What the guard does not see
- `--lines` sees line counts only. A same-line edit that adds a citation or a form (a `Next:` label, a tier-2 section) moves
  stored runs and is seen by `--regen` alone; CG4's plain words moved nothing.
- `--regen` re-runs every stored run the newest regen names, about 100 s. The newest regen is chosen by row number among
  `object-NEXT887/rowN/` holding both `regen_N.sh` and `regen-N.out`, so a later row that stores a new regen becomes the
  guard's subject with no edit here.
- The scored sha moves only when a new regen output is stored. A row that must add a line to a stage file re-scores the
  stored runs and stores a new regen in the same act.
