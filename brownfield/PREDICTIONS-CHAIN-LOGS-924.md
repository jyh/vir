# PREDICTIONS-CHAIN-LOGS-924 — STATUS-vir row 924: chain_logs over the 19 plain theorems row 923 left UNMEASURED
Pinned BEFORE tools/chain_logs.py is changed or run on these chains. No Lean. The predictions are the STATUS rows' own words
(rows 517-527, 705 and 722: the logs each names, and its build counts) and the module each log's header built. This page
scores them on a second axis: which RESULTS file CITES each log.

## The cut, declared at the pin
Row 924 is the 19 plain theorems `headline_rows --chains 23` reads UNMEASURED (rows 517 1 · 518 1 · 520 2 · 521 3 · 526 1 ·
527 2 · 705 3 · 722 6) and the L1/L2 stages. This page takes the THREE chains that build those 19 theorems: the probes (rows
517-527), sudo p1 (row 705) and c-ares item 5 at x86 (row 722). The L1/L2 stages go to a new row, with the reason: they hold
no headline theorem (the population reads MEASURED 74 without them, CS9), they need their own stage files read from rows
528-561, and the uncovered numbers there are bf-086..197 (112), not bf-092..197 as row 924 wrote: bf-086..091 (LandAllLimits,
Stepper, GreenStep) follow the probes' last log and precede the L1 stages.

## ⚠️ What is NOT blind here (declared)
Read before this pin: STATUS rows 517-527, 705 and 722 in full; the first line (module) and last `saltbuild EXIT=` of every
log bf-045..092 and bf-393..460; the subject of the commit that ADDED each stage file below; the file names in logs/. No stage
file below has been opened. What stays blind: whether each stage file cites its stage's logs, and only those.

## A defect found before the pin: logs under 100 are stored zero-padded
logs/ holds bf-001.log .. bf-099.log (99 names, `bf-0NN.log`) and bf-100.log upward. chain_logs opens `bf-%d.log`
(`exists` and `header_module`), so every number under 100 reads ABSENT. No declared span so far reaches below bf-198, so no
stored run has met it. The fix: one path function, `bf-%03d.log` (identical to `bf-%d.log` for every n >= 100, so no stored
run moves), and selftest L3 widened, not a new arm (the printed `5 of 5` line is in five stored runs): every `bf-N.log` name
in logs/ reads present. Red first: chain 24 declared and run on the UNFIXED tool (CS2).

## The chains declared (appended after chain 23; nothing else in CHAINS changes)
Each stage's files by its row's words (the record cell or the row's text), never by name. Rows 519 (a seat page) and 523 (a
push condition) build nothing and add no brownfield file: no stage.

**Chain 24, `the probes through the proved compiler (rows 517-527)`, span bf-051..085 (35 numbers):**

| S | stage (row) | files | predicted logs (from) | n |
|---|---|---|---|---|
| 1 | stage A, u32_add typed (row 517) | RESULTS-TYPED-PROBE | 051..052 (red at the statement, green) | 2 |
| 2 | stage B, u32_add_x86_proved (row 517) | RESULTS-TYPED-PROBE-B | 053, 055, and 061 (row 520's first act is recorded in this file's Add. 2, so the earlier stage takes it) | 3 |
| 3 | land (row 518) | RESULTS-LAND | 056..059 ("4 builds") | 4 |
| 4 | the target-side price (row 520) | PRICE-TARGET-SIDE | none (a design note before any proof) | 0 |
| 5 | u32_add concrete, steps 1-4 (row 521) | RESULTS-TARGET-B1 .. -B5 | 062..077 (step 1 bf-062; "bf-063 to bf-075"; bf-076/077) | 16 |
| 6 | autoImplicit off (row 522) | RESULTS-AUTOIMPLICIT | 060 (the statement audit READ-518 F1 called a selection); 063/064 go to S5 by its range | 1 |
| 7 | land concrete (row 524) | RESULTS-TARGET-LAND | 078..080 (the size probe, bf-079, bf-080) | 3 |
| 8 | ilen survey (row 525) | SURVEY-ILEN | none ("no build") | 0 |
| 9 | land 1 && 1 (row 526) | RESULTS-TARGET-LAND11 | 081..082 | 2 |
| 10 | land every a b (row 527) | RESULTS-TARGET-LANDALL | 083..085 ("3 builds") | 3 |

UNCITED predicted: **bf-054** (Brownfield.TLLiftPhi, row 516's module, built at stage B's source hash; no row here names it).
Total 34 attributed, 1 UNCITED, 0 ABSENT.

**Chain 25, `sudo p1 through the B chain (row 705)`, span bf-400..411 (12 numbers; row 705: "12 logs: 7 green, 5 pinned
reds"):** 0a RESULTS-SUDO-P1-CV0 400 (1) · 0b RESULTS-SUDO-P1-CV 401..403 (3) · 1 RESULTS-SUDO-P1-TYPED 404 (1) · 2
RESULTS-SUDO-P1-STATICS 405..406 (2) · 3 RESULTS-SUDO-P1-SRC 407 (1) · 4 RESULTS-SUDO-P1-X86 408..409 (2) · item 5
RESULTS-SUDO-P1-ITEM5-X86 410..411 (2). Total 12, 0 UNCITED, 0 ABSENT.

**Chain 26, `c-ares item 5 at x86 (row 722)`, span bf-412..456 (45 numbers; row 722: "Row 722 whole: 45 logs"):** four
functions in the row's order, each 0a · 0b · 1 · 2 · 3 · 4 (files RESULTS-CARES-SIZE-*, -COUNT-*, -ENCODE-FIXED-*,
-ENCODE-*, each CV0 · CV · TYPED · STATICS · SRC · X86), the 1.11.0 writer's TIGHT stage after its X86, then the version
corollary (RESULTS-CARES-VERSIONS-X86). PRICE-CARES-ITEM5-X86 is row 721's page and builds nothing: no stage.

| function | 0a | 0b | 1 | 2 | 3 | 4 | tight | n |
|---|---|---|---|---|---|---|---|---|
| size (Zv) | 412 | 413..415 | 416 | 417..418 | 419 | 420..421 | | 10 |
| count (Kv) | 422 | 423..425 | 426 | 427..428 | 429 | 430..431 | | 10 |
| 1.12.0 writer (Fv) | 432 | 433..436 | 437 | 438..439 | 440..441 | 442..443 | | 12 |
| 1.11.0 writer (Ev) | 444 | 445..446 | 447 | 448..449 | 450 | 451..452 | 453..454 | 11 |
| versions | | | | | | | | 455..456: 2 |

Total 45, 0 UNCITED, 0 ABSENT.

## Predictions
| id | what | prediction |
|---|---|---|
| CS1 | the run, fixed tool | no REFUSED; 26 sections |
| CS2 | RED FIRST: chain 24 on the UNFIXED tool | its section reads **0 attributed, 0 UNCITED, 35 ABSENT** (no REFUSED: the span check reads citations, not files); chains 25 and 26 read as CS4 and CS5 |
| CS3 | chain 24, fixed | **34 attributed, 1 UNCITED (bf-054), 0 ABSENT**; per stage 2 · 3 · 4 · 0 · 16 · 1 · 3 · 0 · 2 · 3 exactly as tabulated |
| CS4 | chain 25 | **12 attributed, 0 UNCITED, 0 ABSENT**; per stage 1 · 3 · 1 · 2 · 1 · 2 · 2 exactly as listed |
| CS5 | chain 26 | **45 attributed, 0 UNCITED, 0 ABSENT**; each of the 26 stages (6 · 6 · 6 · 7 · 1) exactly as tabulated |
| CS6 | the rows' totals | chain 25's total = row 705's "12 logs"; chain 26's = row 722's "45 logs" |
| CS7 | the first 23 sections and LIMITS | byte-identical to object-NEXT887/row923/chain-logs-923.out (the new spans meet no old one: the old spans start at bf-198 or later and none covers 400..456; so no OWNED BY line is added anywhere) |
| CS8 | stored runs | run_916 (vs price917), run_918, run_920, run_921, run_922 and run_923 regenerate exactly as at this pin's control (`diff -r`: price917 0 lines; row918 only run_918.sh; row920 only run_920.sh and headline-rows-pre.out; row921 only its three sources and red/; row922 and row923 only their three sources) |
| CS9 | population (`--chains 26`) | 74 · MEASURED **74** · UNMEASURED **0**; the 19 newly measured carry ONE label each (rows 517-527 the probes' title, 705 sudo p1's, 722 c-ares item 5's); the other 55 theorem lines byte-identical to row 923's headline-rows.out |
| CS10 | selftests and the mutant | chain_logs 5 of 5 (L3 widened), headline_rows 3 of 3, row920_mutants 1 of 1; the mutant restoring `bf-%d.log` reds **L3 only** (rc 1) |

## What would show this page wrong
- An EARLIER stage file citing a later log. Likeliest: RESULTS-TYPED-PROBE's Add. 2 (the auto-bound correction, added in
  land's commit 1bc6b29) citing bf-056 or bf-060 (S1 gains, S3 or S6 loses); RESULTS-SUDO-P1-CV, -TYPED, -STATICS and -SRC,
  added in ONE commit (d36ff6bd), citing each other's logs (S0b gains); a c-ares stage annotated after a later function.
- S5/S6: if no TARGET file cites the range bf-063..075, AUTOIMPLICIT takes 063/064 (S5 14, S6 2 or 3). This and bf-060's
  stage are the weakest predictions on the page.
- bf-054 cited by TYPED-PROBE-B (S2 4, UNCITED 0).
- A span end its stage does not cite (TYPED-PROBE and bf-051; TARGET-LANDALL and bf-085; SUDO-P1-CV0 and bf-400;
  SUDO-P1-ITEM5-X86 and bf-411; CARES-SIZE-CV0 and bf-412; CARES-VERSIONS-X86 and bf-456): REFUSED, the run stops.
- CS2 not as predicted: the defect is not what this page says it is.

## LIMITS
The rows state a subset of the logs; the headers name a module; this page reads citations. All three are labels, not
provenance records. The title rows are labels. bf-086..197 stay in no chain until the L1/L2 row.

## Addendum 1 (2026-12-07 22:3x PST; after the first two runs, BEFORE any rule change; the predictions above are unchanged)
The chains were declared as data at f8e8c1d9's successor, the rule unchanged, and run twice:
- `--chains 26`: **REFUSED: a range bf-196..456 wider than 60 logs** (rc 5). The line is RESULTS-CARES-VERSIONS-X86.md:19, which
  quotes tools/s2b_stage_census.py's population ("population bf-196..bf-456: 261 logs"): a census population, not a typo
  and not a run. CS1 is FALSE as pinned; this page did not name the shape.
- `--chains 24`: chain 24 reads 0 attributed, 0 UNCITED, 35 ABSENT, and the first 23 sections are byte-identical to
  row923/chain-logs-923.out (CS2's first clause; its second, chains 25 and 26 on the unfixed tool, cannot be read: REFUSED).

The remedy, pinned here before it is written: a range wider than 60 no longer refuses the run. It is read as its two ends
only (as `bf-A` and `bf-B` already are, singly), and the chain whose file holds it prints one line in its section,
`  WIDE    bf-A..B in FILE (read as its two ends; a population or a typo, never a run)`. Selftest L2 gains a fixture (a wide
range reads its two ends and is reported), so the printed `5 of 5` line is unchanged; restoring the refusal reds L2 only.
- CS1' (replaces CS1 for the scoring run): no REFUSED; 26 sections; **exactly one WIDE line in the run**, in chain 26's
  section, bf-196..456 in RESULTS-CARES-VERSIONS-X86.md. No other section changes: no file of chains 1-23 holds a wide
  range (each of their stored runs completed), and no chain 24/25 file does (the line-by-line search above found one line).
- CS10' (adds to CS10): the mutant restoring the refusal reds **L2 only**.
- Chain 26's predictions (CS5) are scored under the remedy: the wide range adds nothing inside bf-412..456.
