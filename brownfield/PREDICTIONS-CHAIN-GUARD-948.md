# PREDICTIONS-CHAIN-GUARD-948 — STATUS-vir row 948: chain_guard refuses a chain run that no regen runs
Pinned BEFORE tools/chain_guard.py changes. No Lean. Row 937 found the guard's blind spot: regen_N never ran run_N, so a rule
change that moved only the K = 42 readings read `--regen` EQUALS. regen_937 closed the spot by running run_935. Its rule ("the
next row that declares a chain past 42 adds run_937 to its regen") was written only in RESULTS-CHAIN-LOGS-937 and STATUS. A page
is not a home, so this row puts the rule in the guard.

## The arm, declared
`--cover`, which runs with both other arms by default. The newest regen is chosen as before. The arm's population, by
construction: every `object-NEXT887/*/run_N.sh` whose text names `chain_logs` or the basename of any .py under tools/ or
object-NEXT887/ whose source names `chain_logs`. It never uses a typed list.
- COVERED: the runs the newest regen script names (its `dir:run_N:` fields).
- PENDING: the newest regen's own row's run. A run is stored after its row's regen, so it is guarded from the next regen on. This
  prints, and it passes.
- UNCOVERED: every other run in the population. Each is named, and the arm exits rc 1.

## Read before this pin
The stored run scripts are run_889 and run_916 to run_937 (18). run_889 (PRICE-MBEDTLS-PSK) names no chain reader, and the other
17 each name at least one. regen_937 names 16: run_916, run_918, run_920 to run_932, and run_935.

| id | what | prediction |
|---|---|---|
| CV1 | `chain_guard --cover` at the tool's commit | rc 0. One line: 17 runs in the population, regen_937 covers 16, PENDING run_937, UNCOVERED 0 |
| CV2 | plant, a later entry: `object-NEXT887/row999/run_999.sh` that calls tools/chain_logs.py, with no regen_999 | rc 1, `UNCOVERED run_999`; the population is 18 |
| CV3 | plant: run_935's field deleted from regen_937.sh | rc 1, `UNCOVERED run_935`; regen_937 covers 15 |
| CV4 | control: a planted `row998/run_998.sh` that calls only a tool that never names `chain_logs` | rc 0; the population stays 17 (the needle does not take every run) |
| CV5 | the default run (no argument) | all three arms run: `--lines` rc 0, `--regen` EQUALS rc 0, `--cover` rc 0; overall rc 0 |
| CV6 | the stored runs | regen_937 at the tool's commit is still EQUAL (the guard is not in any stored run) |

CV2-CV4 run in a scratch detached worktree at the tool's commit, which is removed after.

## What would show this page wrong
A reader that names `chain_logs` only through a third file (a run → score → a module that imports chain_logs) would be outside
the population if no file the run names names chain_logs. The census above found none, so CV1's 17 is the falsifier.

## LIMITS
The population is the run scripts' text, not a trace of what they execute. PENDING trusts the row order: a row that stores a
run without ever writing a later regen stays PENDING until one exists, and the arm says so on every run.
