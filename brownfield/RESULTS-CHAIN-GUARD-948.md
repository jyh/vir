# RESULTS-CHAIN-GUARD-948 — chain_guard refuses a chain run that no regen runs (STATUS-vir row 948)

Scored 2026-12-08 by the 263rd vir head on the local branch `brownfield-layer`, against PREDICTIONS-CHAIN-GUARD-948. The pin is
**9dca3ca6**, committed before the tool changed. The tool is at **8fe2706d**. No Lean. CV2-CV4 ran in a scratch detached
worktree at 8fe2706d, which was removed after (object-NEXT887/row948/plants-948.out). CV5 and CV6 ran at the branch's working
tree (guard-948.out).

## Verdict: 6 of 6 HOLD
| id | verdict | measured |
|---|---|---|
| CV1 | HOLDS | `--cover` rc 0: 17 stored runs name a chain reader (26 reader files), regen_937 runs 16, PENDING run_937, UNCOVERED 0 |
| CV2 | HOLDS | a planted row999/run_999.sh that calls chain_logs.py: `UNCOVERED run_999`, population 18, rc 1 |
| CV3 | HOLDS | run_935's field deleted from regen_937.sh: `UNCOVERED run_935`, regen_937 runs 15, rc 1 |
| CV4 | HOLDS | a planted row998/run_998.sh that calls only check_generated.py (0 `chain_logs` in it): population 17, rc 0 |
| CV5 | HOLDS | the default run: `--lines` 360 files, 0 changed since 26ff899f; `--regen` EQUALS; `--cover` as CV1; rc 0 |
| CV6 | HOLDS | regen_937's stdout EQUALS regen-937.out at the tool's commit |

## What this homes
Row 937's rule was a sentence: "the row that declares chain 43 or later adds run_937 to its regen". It is now an arm of the guard
that row 940 asks every chain-file editor to run. A row that stores regen_N and leaves out an earlier chain run reads
`UNCOVERED`, rc 1. Until a later regen exists, run_937 reads PENDING on every run.

## LIMITS
The population is the run scripts' text, not a trace of what they execute. It holds every run that names chain_logs or a .py
file that names it, so a run that reaches chain_logs only through a third file would be missed. The census found none (CV1's 17
equals the count by hand before the pin). PENDING trusts the row order.
