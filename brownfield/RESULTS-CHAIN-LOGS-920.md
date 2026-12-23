# RESULTS-CHAIN-LOGS-920 — STATUS-vir row 920 part (a): the measured logs of four more hardened chains, and the population (no Lean)
Against PREDICTIONS-CHAIN-LOGS-920 (pinned 2e2f1ca6, before chain_logs was extended or run on these chains). **9 of 9 HOLD.**
Outputs in object-NEXT887/row920/. `bash object-NEXT887/row920/run_920.sh OUT` (run from brownfield/) regenerates them. A
`diff -r` with that directory differs in two files only: run_920.sh, and headline-rows-pre.out, which was stored at the pin.
This was checked twice: a first run whose outputs were stored, then a second run compared with them.

## Scores
| id | verdict | measured |
|---|---|---|
| CN1 | **HOLDS** | rc 0, no REFUSED: the first and last stage of each of the four spans cite its ends |
| CN2 | **HOLDS** | c-ares item 5 hardened, bf-473..542: size 17 (473..489) · StepJ 3 (490..492) · count 13 · T move-form 1 (506) · fixed writer 14 · 1.11.0 writer 13 · versions 6 · grounded p1 3 = 70 · 0 UNCITED · 0 ABSENT |
| CN3 | **HOLDS** | sum_copy hardened, bf-543..552: 10 (SJ-0, 0b 3 · SJ-1 2 · SJ-2, 2b 3 · SJ-3 2) · 0 · 0 |
| CN4 | **HOLDS** | grounding, bf-553..579: GS-1 5 · GS-2, 2b 6 · GS-3, 4 8 · GS-5..5d 8 = 27 · 0 · 0 |
| CN5 | **HOLDS** | hardened `_of_gen` twins, bf-650..651: 2 · 0 · 0 |
| CN6 | **HOLDS** | the new output's first 142 lines `cmp` 0 with row918/chain-logs-918.out's lines before its LIMITS; the 3 LIMITS lines `cmp` 0; OWNED BY lines 24 before and 24 after, none in the new sections |
| CN7 | **HOLDS** | run_918.sh (`--chains 10`): `diff -r` against row918/ lists run_918.sh alone. run_916.sh (`--chains 3`): `diff -r` against price917/ rc 0 (price917/ keeps no copy of the script) |
| CN8 | **HOLDS** | headline_rows after the change: 74 · MEASURED 40 · UNMEASURED 34 (the 32 plain theorems, plus row 812's 1 and row 813's 1) |
| CN9 | **HOLDS** | chain_logs selftest 5 of 5; headline_rows selftest 3 of 3; row920_mutants M1 rc 1, red H2 only |

## The table (the four chains added)
| chain | span | logs | UNCITED | ABSENT |
|---|---|---|---|---|
| c-ares item 5 hardened (rows 734-740) | bf-473..542 | 70: the four functions and their version theorem 63 (size 17, count 13, the writers 14 + 13, versions 6) · grounding 3 · StepJ 3 · T move-form 1 | 0 | 0 |
| sum_copy hardened (row 743) | bf-543..552 | 10 | 0 | 0 |
| the plain headlines grounded (row 744) | bf-553..579 | 27 | 0 | 0 |
| hardened `_of_gen` twins (row 754) | bf-650..651 | 2 | 0 | 0 |
With row 918's ten chains, tools/chain_logs.py now declares fourteen. Their spans cover bf-473 to bf-873 with one gap,
bf-652..659 (rows 755, 756 and 760, which add no headline theorem).

## Beyond the predictions (readings, not scored)
- **Row 744's "8 probes" are all cited.** Every log in bf-553..579 is cited by a GS file, so the row's 27 is a census, not a
  span. The predictions page named this as the likeliest UNCITED case.
- **No context citation moved a log.** Every stage's measured run equals the range its row states. That includes StepJ's
  bf-490..492, which the page inferred from the gap: row 736 states "3 logs" with no numbers.
- **The c-ares item 5 hardened chain carries two infrastructure rows.** StepJ (the hardened stepper, 3 logs) and T's
  move-form rule (1 log) sit inside its span. Without them the chain's program figure is 66, and 63 without its grounding.

## The population (tools/headline_rows.py)
Before (stored at the pin): MEASURED 30 · UNMEASURED 44. After: MEASURED 40 · UNMEASURED 34. The ten theorems that moved are
row 734's 1, 735's 1, 738's 3, 739's 1, 743's 1 and 754's 3. **Still unmeasured, unmeasured not zero:**
- the 32 plain theorems, rows 517-722: the probes, compile_x86, X86Gen, and the plain chains of crc32, strlcpy, D6, adler,
  sum_copy, m2, p1 and c-ares item 5;
- rows 812 and 813, the m2 and sum_copy `_out` twins;
- the six `_out` twins of rows 803 and 804. The label reads them MEASURED BY c-ares whole, because that chain's title covers
  rows 783-811, but their logs are among c-ares whole's UNCITED (the predictions page's label-limit reading).
The `_out` twins (rows 803-813) are one chain to declare. The plain chains are the other: their rows state no `N logs bf-M`
figure, and their S2B parts are stated per program by NAME in SURVEY-S2B-FIFTH Addendum 2, a second axis this tool's
citations can be scored against.

## Tool changes
- tools/chain_logs.py: four chains after row 918's ten. Nothing else changed.
- object-NEXT887/row918/run_918.sh calls `--chains 10`, so it still regenerates row918/ exactly.
- NEW tools/headline_rows.py (the population by construction; selftest H1-H3) and tools/row920_mutants.py (M1).

## LIMITS
The tool's own LIMITS, as printed: a citation is not a provenance record; a log that two stages cite is counted once, at the
earlier stage; spans are declared and only their ends are checked; no cost per log is read. headline_rows' LIMIT: a covering
row range is a label. The predictions are the closing rows' figures, two of them derived from those rows' words (a gap and a
difference).
