# RESULTS-CHAIN-LOGS-937 — STATUS-vir row 937: the placeholder rule
Scored against PREDICTIONS-CHAIN-LOGS-937 (pin **e2d59cfd**). The rule and regen_937 are at **26ff899f**. No Lean. To reproduce
from brownfield/: `bash object-NEXT887/row937/run_937.sh OUT`, then `diff -r object-NEXT887/row937 OUT`. The diff shows only the
scripts and the files run_937 reads as stored: red/, shapes-after.out, regen-937.out and guard-937.out. `bash
object-NEXT887/row937/regen_937.sh SCRATCH` reproduces regen-937.out, and `python3 -I tools/chain_guard.py` reads rc 0 on both arms.

## Verdicts: 12 of 13 HOLD, 1 FALSE as worded (score_937 `12 of 13 HOLD; reproduces RECORDED`; plants_937 13 of 13 flip as named)
| id | verdict | reading |
|---|---|---|
| PH1 | HOLDS | red first, with L2's fixture on the old `ONE`: `SELFTEST FAIL L2: placeholders … read [0, 85, 86], not [86]`, `SELFTEST FAIL: 4 of 5 arms`, rc 1 |
| PH2 | HOLDS | `SELFTEST PASS: 5 of 5 arms`. M1 (the old `ONE`) reds L2 only and reads PREDICTIONS-T-LAYER.md as [0, 26, 27, 28]; the tool reads [26, 27, 28] |
| PH3 | HOLDS | axis 1: the same 418 files, token counts and 3 hits, now `not read`. axis 2: 891 pages and 14 hits, all `not read`: the 5 found before, plus 9 in the predictions page |
| PH4 | HOLDS | `--chains 42` byte-identical to row935/chain-logs-935.out |
| PH5 | HOLDS | census at 42 is row 935's with the five rewrites: 121 citations (114 · 7), chain 42 `0 ·  0`, the NO SPAN line for log 0 gone, population 6 (86, 304, 1063..1066), `without 0`; 360 chain files |
| PH6 | HOLDS | late at 42 is row 935's without chain 42's LIMIT line, with `0 numbers a LIMIT in 0 chains` |
| PH7 | HOLDS | uncovered_924, headline_rows, the shim at 42 and census_928's selftest are byte-identical to row 935's |
| PH8 | HOLDS | run_935 as stored: `rc=1 last=[run_935: rc 1] files=10 same=6 differ=4`, which are census-935, late-42, plants-935 and score-935. In score-935 `CL12  HOLDS (RECORDED FALSE)` and `12 of 13 HOLD; DIFFERS from RECORDED`. In plants-935, CL7's and CL12's plants read `NOT AS NAMED`, and the count is `10 of 12` |
| PH9 | HOLDS | regen_935 at the rule: rc 0, its fifteen summary lines unmoved. The guard's diff is exactly one new hunk `16a18,19`, which adds the two RULE lines, and the right-hand numbers `31a35,39` and `42,43c50,53` (each +2). `--regen` rc 1, `--lines` rc 0 (360, 0 changed since 4a9626a6) |
| PH10 | HOLDS | regen_937 rc 0. Through run_932 it differs from regen-935.out by PH9's lines only, and run_935's block is PH8's |
| PH11 | HOLDS | at 26ff899f: `--lines` 360 files, 0 changed since 26ff899f; `--regen: regen_937 rc 0, stdout EQUALS`; rc 0 |
| PH12 | **FALSE as worded** | the plant read `--regen` rc 1 as predicted. But every block moved, not only run_935's: all 16 runs read rc 1, and run_935 read same 7, not same 10 |
| PH13 | HOLDS | the new `ONE` alone, with the docstring as pinned: `--regen: regen_935 rc 0, stdout EQUALS`, while run_935 moved (PH8) |

## Why PH12 is false: the plant was not the old tool
PH12's plant restored the old `ONE` but left the new L2 fixture in place. That tree is not the tool as it was before row 937:
its selftest reds (PH1's red), and every run in regen_937 stores that selftest. Fifteen runs store it directly, and run_916 stores
mutants whose red arms now include L2. So the change reached every block (red/guard-plant-old-one.out). The page predicted the
right guard verdict on the wrong subject.
**The isolating plant, declared after the score and not a prediction:** the old `ONE` with the L2 fixture removed too, which is
the tool as it was before row 937 with the docstring as it is now (red/guard-plant-pre937-code.out). There `--regen` reads rc 1,
and only run_935's block and the last line move: run_935 reads `rc=0 … same=10 differ=0` and the regen reads `regen_937: rc 1`.
That plant matches PH12's text (score_937's READ line), and it shows what PH12 was for: regen_937 sees a move at K = 42.
**A finding from the failed plant:** the placeholder rule is now guarded through all 16 stored runs, because each one stores the
selftest. A regression of the rule turns the guard red at every row from 916 on, not only through run_935.

## The guard (row 940), measured
- **The blind spot, reproduced (PH13):** regen_N never ran run_N. So a rule change that moves only the K = 42 readings read
  `--regen` EQUALS while run_935 moved. regen_937 now runs run_935, with a declared rc per run (run_935's is 1: CL12 holds where
  its RECORDED says FALSE). This closes the spot for K ≤ 42 only. A run is guarded from the next regen on, so the row that
  declares chain 43 or later adds run_937 to its regen.
- One regen now runs 16 stored runs, about 3 min.

## What changed
- tools/chain_logs.py: `ONE` is `bf-(\d+)(?![0-9A-Za-z_])`. The docstring's RULE gains 2 lines, `ONE` gains a comment above it,
  and selftest L2 gains the placeholder fixture (still 5 arms).
- NEW object-NEXT887/row937/: shapes_937.py, row937_mutants.py, regen_937.sh, run_937.sh, score_937.py, plants_937.py. Stored
  outputs: red/ (shapes-before, selftest-red, guard-rule-only, guard-at-rule, guard-plant-old-one, guard-plant-pre937-code),
  shapes-after.out, regen-937.out, guard-937.out, and run_937's eleven outputs.
- **RESULTS-CHAIN-LOGS-935's run no longer reproduces at the tool's tip:** run_935 now exits rc 1. Its record stands at 4a9626a6,
  and regen-937.out prints the four DIFFERS. Under the rule, CL12's wording holds. CL7 stays FALSE on its "10": as row 935
  found, that figure was the page's own needle defect (the census reads 7).

## Read after the score (declared)
- The isolating plant (above).
- A second run of run_937 into a fresh OUT: 11 of 11 outputs byte-identical.

## LIMITS
The rule reads a shape, not a meaning: a suffix label such as `bf-12a` (log 12, part a) also cites nothing, and none occurs.
`RANGE`'s second number is not guarded. A placeholder written as a real number (for example `bf-000`) is invisible to a
shape census. shapes-after.out is a census of the tree as it stood when it ran, and a new page moves it by design, so it is outside
run_937.
