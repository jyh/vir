# RESULTS — STATUS-vir row 912: a REPRINT table for every stored T term (PREDICTIONS-TL-REPRINT, pinned at 5d3e5ace)

Scored 2026-12-08 by the 245th vir head on local branch `brownfield-layer`. Python only, 0 logs. **4 HOLD; TR3 PART: its subset
holds, its COUNT is FALSE** (25, not 26: the 26th recorded command is in a second table, below).
**"Every recorded command reprints its stored term byte for byte" (row 733) is now a check, not a sentence:** tools/tl_reprint.py
reprints all 70 generated TL files from TL-REPRINT.tsv at this checkout's T, and refuses if a generated file is not in the table.

| id | verdict | measured |
|---|---|---|
| TR1 | **HOLDS** | `population: 71 generated TL files (git ls-files + header); table: 70 rows + 1 EXEMPT` (probes/tlreprint/run.out); the population is read from the tree, never from the table. The EXEMPT file is attempts/RefuteJProbe.lean. |
| TR2 | **HOLDS** | `TL-REPRINT 70/70 IDENTICAL`, `tl_reprint: rc 0`, with T at 87c9b844 (row 910's rules exist and are off). |
| TR3 | **PART: subset HOLDS; count FALSE** | `cut_planner names 25 TL files; not rows: 0`. Predicted 26, typed from the read's "44 of 70 have no command", whose population was TWO tables: cut_planner's PROGRAMS + EXTRA (25) and tools/mk_unesc_w_0a.py's TERMS (one more, Brownfield/TL_unesc_w_mcvj.lean, which is row 65 here). The tool checks cut_planner's set only. |
| TR4 | **HOLDS** | `tl_reprint selftest: 5 of 5 arms hold`: a one-byte change rc 1; a dropped row rc 2 (UNTABLED); an extra generated path rc 2 (UNTABLED); a missing .ll rc 2 (MISSING-LL); the clean run rc 0 (probes/tlreprint/selftest.out). |
| TR5 | **HOLDS** | probes/tlreprint/mutants.out: **M-POP** (population check skipped) reds exactly "a dropped row" and "an extra generated path" (3 of 5 hold); **M-CMP** (same length for same bytes) reds exactly "a one-byte change" (4 of 5 hold). The tool restored and checked by cmp after each. |

## The table and its source
TL-REPRINT.tsv has a row per generated TL file: `tl`, `name`, `ll`, `flags` (T's boolean keywords, then ` oneregion=…` / ` intag=…`).
Each row is the first matching command of a non-author reprint census (row 907's read, its NOTE 3); the census is the SEED, and
this tool re-verifies every row at every run. A row proves that ONE command prints its file; it does not say the command is the one
a RESULTS file used (cut_planner pins those for its programs, and TR3's subset check ties the two tables).

## Limits
- It reprints with T at the checkout it runs in. A future T that changes a default term fails a row here, which is the point.
- EXEMPT lines are read, not reprinted: RefuteJProbe.lean inlines two terms by hand, and each is printed by its own row.
- Python only; no Lean is built.
