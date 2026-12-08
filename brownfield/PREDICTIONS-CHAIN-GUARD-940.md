# PREDICTIONS-CHAIN-GUARD-940 — a tool that refuses the chain-file line hazard (STATUS-vir row 940)

Pinned 2026-12-08 by the 262nd vir head on local branch `brownfield-layer`, BEFORE the tool is written or any of it is run.
No Lean.

**The hazard (row 936's finding).** A dated insertion that ADDS a line to a declared chain stage file moves stored runs that
keep line numbers (run_925's census stores line numbers and a total). `regen_935.sh` prints such a change as `DIFFERS` and
still exits 0: its rc fails only on a run's rc, an extra file or a wrong last line. Row 936 caught two line-adding insertions
by reading regen's output by eye, before any commit; nothing refused them.

**The tool (to be written after this pin): `tools/chain_guard.py`**, from brownfield/.
- `--lines`: the declared stage files are every file of every chain in `tools/chain_logs.py`'s `CHAINS`, derived at run time.
  The SCORED SHA is the commit that last stored the newest regen output (the newest `object-NEXT887/row*/regen-*.out`,
  chosen by its row number). Each stage file's line count at the working tree is compared with its count at that sha. Any
  difference is refused (rc 1), naming the file and both counts.
- `--regen`: the newest regen script runs into a fresh scratch directory. Its stdout is compared byte for byte with the stored
  output beside it, which already carries the two known row927 DIFFERS lines, so the expectation is that file and is never
  typed. Any difference is refused (rc 1) and the diff printed.
- The home: the tool refuses mid-act, and `tools/chain_logs.py`'s docstring (the file a chain editor reads) names it.

## Predictions
| id | prediction | how scored |
|---|---|---|
| CG1 | `--lines` at the pin's tree: rc 0, 0 stage files changed since the scored sha 4a9626a6 | its printed count and rc |
| CG2 | `--regen` at the pin's tree: rc 0, the fresh regen_935 stdout byte-equal to `object-NEXT887/row935/regen-935.out` | its rc and verdict line |
| CG3 | THE RED. In a scratch worktree, one new line inserted after line 1 of chain 1's first stage file (`RESULTS-DN-0A.md`): `--lines` rc 1 naming exactly that file, with its count up by 1; `--regen` rc 1 with `row925/census-925.out` among its DIFFERS; and `regen_935.sh` itself on that same tree ends `regen_935: rc 0` (the hazard, reproduced) | the three rcs and the named files |
| CG4 | A same-line insertion (no newline; plain words, no log citation and no form) appended to line 1 of the same file: `--lines` rc 0 and `--regen` rc 0 | the two rcs |
| CG5 | After each scratch edit is restored, `--lines` and `--regen` both read rc 0 again | the rcs |

**What would show this wrong:** CG2 red at the pin (a stored run that no longer regenerates, a finding in its own right); CG3's
`--regen` green (the line move reaches no stored run, so `--lines` would refuse a harmless edit, a false refusal to report);
CG4 red (a same-line insertion also moves a stored run, so `--lines` alone is not a sufficient guard).
