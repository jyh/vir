# PREDICTIONS-CHAIN-LOGS-921 — STATUS-vir row 921: chain_logs over the hardened `_out` twins and G_mem, their composition
Pinned BEFORE tools/chain_logs.py or tools/headline_rows.py is changed or run on these chains. No Lean. The stage figures below
are the closing STATUS rows' own words (rows 800, 803, 804, 810, 812, 813 and 814, read 2026-12-08); none of the seven stage
files has been opened.

## ⚠️ What is NOT blind here (declared)
Row 920's stored output (object-NEXT887/row920/chain-logs-920.out, at 8d8d604a) was read before this pin. Its c-ares whole
section lists the UNCITED logs bf-769..787 and bf-868 with the modules their headers built, and every c-ares whole stage's
logs in bf-788..873, its UNCITED bf-855, bf-870 and bf-871, and its ABSENT bf-797 and bf-799. So:
- every prediction about logs ANOTHER chain owns (TW4, TW5, the c-ares whole lines of TW6) was read off that output;
- the split of row 804's logs among its three parts (TW3's 8 · 4) agrees with the module names seen there (X86OutUpj/Bj for
  bf-776..783, X86OutSvj/Uj for bf-784..787). Row 804 states "8 logs" for p1 and B1; it states no figure for strlcpy and D6.
What stays blind: whether each stage FILE cites its own logs, and only those. That is what this row measures.

## The chains declared (appended after row 920's fourteen; nothing else in CHAINS changes)
| # | title | span | stages, in order (stage files by NAME, read from `ls` only) |
|---|---|---|---|
| 15 | G_mem, the generic memory composition (row 800) | bf-769..770 | G_mem: RESULTS-COMPOSE-MEM-T.md |
| 16 | hardened _out twins (rows 803-813) | bf-771..883 | c-ares 1.11.0 writer (row 803): RESULTS-READBACK-T.md · c-ares 1.12.0 writer (row 804): -T-2 · sudo p1 and B1 (row 804): -T-3 · strlcpy and D6 (row 804): -T-4 · the six grounded (row 810): RESULTS-OUT-GROUND.md · m2 (row 812): -T-5 · sum_copy (row 813): RESULTS-SUMCOPY-OUT.md |

G_mem is its own chain, not a stage of 16: it adds no headline theorem, so its title `(row 800)` labels nothing in
headline_rows, while a title `(rows 800-813)` would put a second label on row 801's two whole-program theorems, which are not
`_out` twins. The queue row said "rows 803-813"; adding row 800 as chain 15 is this pin's choice (row 810 itself says "the
six `_out` twins of rows 800–804", and G_mem is the composition every twin applies).

## The tool change, declared before it is made (red first)
`--chains K` today reports the first K chains but reads OWNED BY over EVERY chain. Chains 15 and 16 lie inside c-ares whole's
span, so the three stored runs that pass `--chains` (run_916 `--chains 3`, run_918 `--chains 10`) and run_920 (all fourteen)
would stop regenerating their directories. The change: under `--chains K`, OWNED BY is read over the same first K chains, so a
run pinned at K reproduces what was declared when it was written; and NEW `headline_rows.py --chains K` reads only the first
K chains' titles. run_920.sh then passes `--chains 14` to both tools.
- **RED commit** (the two chains appended, run_920.sh at `--chains 14` for chain_logs only, no scoping yet): the three runs
  are re-run and their diffs stored in object-NEXT887/row921/.
- **FIX commit**: the scoping, headline_rows' flag, run_920.sh's headline call at `--chains 14`, NEW run_921.sh, the outputs.
Control at this pin (8d8d604a, before any change): all three regenerate exactly (`diff -r`: price917 0 lines; row918 only
run_918.sh; row920 only run_920.sh and headline-rows-pre.out).

## Predictions
| id | what | stated by | prediction |
|---|---|---|---|
| TW1 | span ends | the spans above | no REFUSED: RESULTS-COMPOSE-MEM-T cites bf-769 and bf-770; RESULTS-READBACK-T cites bf-771; RESULTS-SUMCOPY-OUT cites bf-883 |
| TW2 | chain 15 | row 800 "bf-769 green at the first build, bf-770 red with ONE error" | 2 attributed (769..770) · 0 UNCITED · 0 ABSENT |
| TW3 | chain 16's stages | row 803 "probe bf-771, bf-772 green …, bf-773 red"; row 804 "bf-774 green …, bf-775 red" and "8 logs" (p1, B1); strlcpy and D6: the gap to bf-787 (NOT BLIND, above); row 810 "bf-868 green"; row 812 "bf-874 green, bf-875 red"; row 813 "8 logs (4 probes, 4 of record)" with probes bf-876..879, and row 814 "bf-883: my footprint guard stopped X86WitCr" | 1.11.0 writer 3 (771..773) · 1.12.0 writer 2 (774..775) · p1 and B1 8 (776..783) · strlcpy and D6 4 (784..787) · the six grounded 1 (868) · m2 2 (874..875) · sum_copy 8 (876..883) = **28 attributed** |
| TW4 | chain 16's other numbers (NOT BLIND) | row 920's stored output | span 113 numbers = 28 + **83 UNCITED** + **2 ABSENT** (bf-797, bf-799, "cited by no chain file") |
| TW5 | chain 16's UNCITED (NOT BLIND) | the same | 80 read `OWNED BY c-ares whole / <stage>`: x86 TOP 2 · x86 S12 4 · x86 S3 40 · X1/X2 7 · size + witness 24 · main 3; three carry no owner: bf-855, bf-870, bf-871 |
| TW6 | c-ares whole, full run | the same | its counts unchanged (146 · 28 · 4); exactly its 20 UNCITED lines bf-769..787 and bf-868 gain an OWNED BY: 769..770 G_mem; 771..773, 774..775, 776..783, 784..787 the four row 803/804 stages; 868 the six grounded. Every other line of the first fourteen chains, and the LIMITS, byte-identical to chain-logs-920.out |
| TW7 | RED (before the scoping) | the reading above | run_916 vs price917: chain-logs.out alone differs, in exactly those 20 lines. run_918 vs row918: chain-logs-918.out alone, the same 20. run_920 vs row920: chain-logs-920.out the same 20, and headline-rows.out in 10 (TW9's eight theorem lines, the POPULATION line, the UNMEASURED-by-row line) |
| TW8 | GREEN (after the scoping) | | all three regenerate exactly as at the control; run_921.sh regenerates object-NEXT887/row921/ except its stored red diffs |
| TW9 | the population after (`--chains 16`) | headline_rows | 74 · MEASURED **42** · UNMEASURED **32**, the 32 plain theorems (rows 517..722, row 920's figures without "812 1 · 813 1"); the six theorems added at rows 803/804 read `MEASURED BY c-ares whole; hardened _out twins` (two labels, the title overlap); rows 812/813's two read `MEASURED BY hardened _out twins`; none reads G_mem |
| TW10 | the selftests | | unchanged: chain_logs 5 of 5, headline_rows 3 of 3, row920_mutants 1 of 1. The scoping's arm is the regeneration of the stored runs (TW7 red, TW8 green), as `--chains` itself was at row 918 |

## What would show this page wrong
- A stage file of chain 16 citing a log of c-ares whole as context (RESULTS-OUT-GROUND copies examples from X86WitEj; the m2
  and sum_copy pages follow the whole's main side, bf-869..873). The log is then attributed in BOTH chains: TW3's total rises
  above 28 and TW4's UNCITED falls below 83. The tool does not flag a log two chains attribute; this page's TW4/TW5 do.
- A log of a stage cited only by its PREDICTIONS page's addendum, never by its RESULTS file (row 804's "2 logs spent by my
  runner"; row 813's four probes). It then reads UNCITED with no owner, and TW3's stage figure falls.
- bf-883 cited only on row 814's price page (PRICE-STALE-WITCR) and not by RESULTS-SUMCOPY-OUT: REFUSED, TW1 FALSE.
- An earlier stage file citing a later stage's log (an addendum): the total holds, a stage figure moves.

## LIMITS
The stage figures are the rows' words, read once; strlcpy and D6's 4 and the OWNED BY readings are not blind (declared
above). A citation is not a provenance record, and a title's row range is a label, not one either. Chain 16's span is
interleaved with c-ares whole's (bf-771..873); chain_logs counts each chain's citations and does not detect a log two chains
both attribute.
