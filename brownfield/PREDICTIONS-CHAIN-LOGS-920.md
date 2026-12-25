# PREDICTIONS-CHAIN-LOGS-920 — STATUS-vir row 920 (part a): chain_logs over the hardened chains whose rows state a figure
Pinned BEFORE tools/chain_logs.py is extended or run on these chains. No Lean. Every figure below is one an earlier page states
(the STATUS-vir row that closed the chain, read 2026-12-08); none is computed by the tool this row extends.

## The population, by construction (NEW tools/headline_rows.py)
For each of the 74 theorems in HEADLINES-BROWNFIELD-X86.tsv (32) and HEADLINES-BROWNFIELD-X86-HARDENED.tsv (42): the commit that
ADDED its declaration's file, the row that commit's subject names, and each declared chain whose title's rows cover that row.
Output at this pin: object-NEXT887/row920/headline-rows-pre.out (rc 0; equal, `cmp` 0, to the scratch script it was written from).
**MEASURED 30 · UNMEASURED 44.** The 44 by adding row: rows 517-527 (the u32_add/land probes) 10 · 579 (compile_x86) 2 · 580
(crc32) 1 · 583 (X86Gen, `_of_gen`) 4 · 585 (strlcpy) 1 · 586 (D6) 1 · 588 (adler) 1 · 596 (sum_copy) 1 · 600 + 607 (m2) 2 · 705
(p1) 3 · 722 (c-ares item 5 plain) 6, which are all 32 plain theorems; and hardened: 734 1 · 735 1 · 738 3 · 739 1 · 743 1 · 754 3 ·
812 1 · 813 1.
**Row 920's typed list was short again:** it named sum_copy hardened, c-ares item 5 hardened, the plain chains of crc32, adler,
strlcpy and D6, and row 744's grounding. By construction, the remainder also holds the plain sum_copy, m2, p1 and c-ares item 5
chains, the probes, compile_x86, X86Gen, the hardened `_of_gen` twins (754) and the `_out` twins (803-813).

**A label limit, read at this pin (not a prediction):** the six `_out` twins added at rows 803 and 804 read MEASURED BY c-ares
whole, because that chain's title covers rows 783-811. Row 918's stored output (object-NEXT887/row918/chain-logs-918.out) lists
their modules' logs (bf-769..787, bf-868) among c-ares whole's 28 UNCITED. The label is a row range, not a provenance record,
and the tool prints that LIMIT.

## This row's part (a), and what it is not
Part (a) covers the four hardened chains whose closing rows state a log figure: c-ares item 5 hardened (rows 734-740), sum_copy
hardened (743), the plain headlines' grounding (744; it adds no theorem of either list) and the hardened `_of_gen` twins (754).
NOT in part (a), by name (each queued, unmeasured, not zero):
- the `_out` twins (rows 803-813). Their prediction could not be blind, because the label reading above has already seen
  their logs.
- the 32 plain theorems' chains (rows 517-722). Their rows state no `N logs bf-M` figure; SURVEY-S2B-FIFTH Addendum 2 states
  the S2B parts per program, counted by NAME, which is a different method from this tool's citations.
- rows 755, 756 and 760 (bf-652..659) lie between two declared spans and add no theorem of either list, so they are outside
  the population.

## The tool change (declared before it is made)
- Four chains appended to CHAINS after row 918's ten, each with its stages (RESULTS files) and its declared span. Nothing else
  in chain_logs.py changes.
- object-NEXT887/row918/run_918.sh calls `--chains 10` (as row 918 did for run_916 with `--chains 3`).
- NEW tools/headline_rows.py (selftest H1-H3) and tools/row920_mutants.py (M1: a title's range read as its first row only).

## Predictions
| id | chain (span) | stated by | prediction |
|---|---|---|---|
| CN1 | all four | the spans below | no REFUSED: each first stage cites its span's first log, each last stage its last |
| CN2 | c-ares item 5 hardened (bf-473..542) | rows 734 "17 logs bf-473..489"; 736 "3 logs" (no numbers: bf-490..492 is the gap between 734 and 735); 735 "13 logs bf-493..505"; 737 "1 Lean log bf-506"; 738 "14 logs bf-507..520" (the fixed writer, its Was) and "13 logs bf-521..533" (1.11.0); 739 "6 logs bf-534..539"; 740 "3 logs bf-540..542" | size 17 · StepJ 3 · count 13 · T move-form 1 · fixed writer 14 · 1.11.0 writer 13 · versions 6 · grounded p1 3 = 70 · 0 UNCITED · 0 ABSENT |
| CN3 | sum_copy hardened (bf-543..552) | row 743 "10 logs bf-543..552" | 10 · 0 · 0 |
| CN4 | the plain headlines grounded (bf-553..579) | row 744 "5 logs bf-553..557" (GS-1), "Logs bf-558..563" (GS-2, 2b), "Logs bf-564..571" (GS-3, 4), "Logs bf-553..579 (27, of which 8 probes …)" | GS-1 5 · GS-2+2b 6 · GS-3+4 8 · GS-5..5d 8 (27 − 19) = 27 · 0 · 0 |
| CN5 | hardened `_of_gen` twins (bf-650..651) | row 754 "2 logs bf-650..651" | 2 · 0 · 0 |
| CN6 | row 918's ten | object-NEXT887/row918/chain-logs-918.out | the new output's lines before the first new header are byte-identical to that file's 142 lines before its LIMITS, and the LIMITS lines are identical. No new span overlaps an old one, so no OWNED BY line changes, and the four new chains print none |
| CN7 | the stored runs | run_918.sh `--chains 10`, run_916.sh `--chains 3` | each regenerates its directory exactly (`diff -r` lists the script alone) |
| CN8 | the population after | tools/headline_rows.py | 74 · MEASURED 40 · UNMEASURED 34, being the 32 plain theorems plus rows 812 and 813 |
| CN9 | the tools | their selftests | chain_logs 5 of 5, unchanged; headline_rows 3 of 3; row920_mutants M1 reds H2 only |

## What would show this page wrong
- A stated figure that counted a log no file of its chain cites. The tool then reads that log UNCITED, and the row's figure was
  a span, not a census. Row 744's 8 probes are the likeliest case.
- A stage file that cites a later stage's log as context. The earliest-stage rule then moves the log: the total holds and a
  stage figure moves. Row 736's control re-proved the size function, so CN2's size and StepJ figures are the exposed pair.
- A span end its stage files do not cite (REFUSED, so CN1 is FALSE). The first likely case is bf-579, where row 744 names a
  "5e" that has no RESULTS file.

## LIMITS
The figures are the rows' own words, read once. CN2's StepJ numbers and CN4's last stage figure are derived from those words (a
gap, a difference), never stated. A citation is not a provenance record (chain_logs' LIMIT); a row range is not one either
(headline_rows'). Part (a) declares four chains. The rest of the population is unmeasured, not zero.
