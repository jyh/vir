# PREDICTIONS-CHAIN-LOGS-923 — STATUS-vir row 923, PART (b1): chain_logs over crc32's S2B chain and its infrastructure
Pinned BEFORE tools/chain_logs.py is changed or run on this chain. No Lean. The predictions are the STATUS rows' own words
(rows 562-580: the logs each names, and its build counts), SURVEY-S2B-NEXT's figure for those rows, and the module each log's
header built. This page scores them on a second axis: which RESULTS file CITES each log.

## The cut, declared at the pin
Row 923 is the 22 plain theorems row 922 part (a) left UNMEASURED. This part takes ONE chain: crc32's S2B with the
program-independent S2B infrastructure in its span (rows 562-580), which covers compile_x86 and compile_x86_proved (row 579)
and crc32_x86 (row 580). The other 19 (the probes, rows 517-527, 10; p1, row 705, 3; c-ares item 5, row 722, 6) and the L1/L2
stages (bf-92..197) go to row 924, with the reason: each needs its own stage files read from its rows, and crc32's 17 stages
alone fill this pin.

## ⚠️ What is NOT blind here (declared)
Read before this pin: logs/s2b-stage-census.out (crc32's lines and INFRA); STATUS rows 553-583's text; the first line (module)
and last `saltbuild EXIT=` of every log bf-196..254; the subject of the commit that ADDED each stage file below; the one line
SURVEY-S2B-NEXT.md:10 (`the baseline: 51 builds for rows 568–580`). No stage file below has been opened. What stays blind:
whether each stage file cites its stage's logs, and only those.

## The chain declared (appended after row 922's twenty-two; nothing else in CHAINS changes)
Chain 23, `crc32 S2B and its infrastructure (rows 562-580)`, span **bf-198..254** (57 numbers). Stages in ROW order, each
stage's files assigned by its row's words (the record cell or the row's text), never by name:

| S | stage (row) | files | predicted logs (from) | n |
|---|---|---|---|---|
| 1 | PX: the x86 price (row 562) | PRICE-CRC32-X86 | 198 (PX1) | 1 |
| 2 | census (row 563) | CENSUS-S2B | none (the row names no build) | 0 |
| 3 | T --cap-var (row 564) | RESULTS-T-CAPVAR | 199 (TL_crc32_cv elaborates) | 1 |
| 4 | CV safety (row 565) | RESULTS-CRC32-CV | 200..202 (red, green, CC4's red) | 3 |
| 5 | CV value (row 567) | RESULTS-CRC32-CV-VALUE | 203 | 1 |
| 6 | TypingB probe (row 568) | RESULTS-S2B-PROBE | 204..205 (2 builds) | 2 |
| 7 | the B chain (row 569) | RESULTS-S2B-CHAIN | 206 (1 build) | 1 |
| 8 | 1: typed (row 570) | RESULTS-S2B-TYPED | 207 (1 build) | 1 |
| 9 | 2: statics (row 571) | RESULTS-S2B-STATICS | 208..209 (green, SF5's red) | 2 |
| 10 | 2: transfer (row 572) | RESULTS-S2B-TRANSFER | 210..211 (2 builds) | 2 |
| 11 | env + generic stage 3 (row 573) | RESULTS-S2B-ENV, RESULTS-S2B-SRC-B | 212, 214, 217, 232, 241, 243 | 6 |
| 12 | srcInRange over eCv' (row 574) | RESULTS-S2B-SRC-A | 213, 215..216, 218..231, 233..240, 242 | 26 |
| 13 | inst (row 575) | RESULTS-S2B-INST | 244..245 | 2 |
| 14 | the thin B chain (row 578) | RESULTS-S2B-THIN | 246..248 | 3 |
| 15 | compile_x86 (row 579) | RESULTS-S2B-X86 | 249, 251..252 | 3 |
| 16 | repoint (row 580 a) | RESULTS-S2B-REPOINT | 250 | 1 |
| 17 | crc32_x86 (row 580 b) | RESULTS-S2B-COMPOSE | 253..254 (green, C5's red) | 2 |

S11/S12, the row words: row 573 names the receipt bf-232 (EnvCv, TransferCv, SrcTransfer) and its stage 1 (ENV: EnvCv, with
SE5's mutant bf-217) and the generic stage 3 (SRC-B: srcInRange_transfer, SrcTransfer bf-214); row 575 scores SB3 (bf-241) and
SB4 (bf-243), SRC-B's predictions, so SRC-B cites them and the earliest-stage rule gives them to S11. Row 574 names bf-233..238,
241 and SA5's mutant bf-242; the 127th head's stage-2 attempts (SrcCv, SrcTyped, the SrcCvS4 profiles, bf-213..231 but 214 and
217) are given to SRC-A (S12), the stage they attempted. This split is the weakest prediction on the page.
Add. 2's crc32 47 reads here as 45 in the span plus bf-196/197 (row 561's CM2-R, RefuteCrc32MC: L2, row 924) outside it; the
span's other 12 are the census's INFRA (198, 199, 204..206, 246..252).

## Predictions
| id | what | prediction |
|---|---|---|
| CR1 | span ends | no REFUSED; 23 sections |
| CR2 | the chain's total | span bf-198..bf-254 (57 numbers), **57 attributed, 0 UNCITED, 0 ABSENT** |
| CR3 | S1-S10 (rows 562-572) | each stage's list exactly as tabulated (1 · 0 · 1 · 3 · 1 · 2 · 1 · 1 · 2 · 2 = 14) |
| CR4 | S11-S13 (rows 573-575) | S11 6 · S12 26 · S13 2 exactly as tabulated; PART FALSE if only their sum, 34 = bf-212..245, holds |
| CR5 | S14-S17 (rows 578-580) | 3 · 3 · 1 · 2 exactly as tabulated |
| CR6 | SURVEY-S2B-NEXT's "51 builds for rows 568–580" | S6 through S17 sum to **51** (bf-204..254) |
| CR7 | the first twenty-two sections and LIMITS | byte-identical to object-NEXT887/row922/chain-logs-922.out: the new span meets no old one (the old spans start at bf-255 or later), so no old UNCITED line gains an owner, and the new chain's lines carry none |
| CR8 | stored runs | run_916 (vs price917), run_918, run_920, run_921 and run_922 regenerate exactly as at this pin's control (`diff -r`: price917 0 lines; row918 only run_918.sh; row920 only run_920.sh and headline-rows-pre.out; row921 only its three sources and red/; row922 only its three sources) |
| CR9 | population (`--chains 23`) | 74 · MEASURED **55** · UNMEASURED **19**; by row `517 1 · 518 1 · 520 2 · 521 3 · 526 1 · 527 2 · 705 3 · 722 6`; the three newly measured (compile_x86, compile_x86_proved, crc32_x86) carry ONE label each, `crc32 S2B and its infrastructure`; every other line unchanged from row 922's headline-rows.out (5 lines differ) |
| CR10 | selftests | unchanged: chain_logs 5 of 5, headline_rows 3 of 3, row920_mutants 1 of 1 |

## What would show this page wrong
- An EARLIER stage file citing a later log (row 922's mirror case): likeliest where stage files share an adding commit
  (ENV, SRC-A and SRC-B at 8f776e4e; THIN, X86 and REPOINT at 80aab1f3), where a page was annotated after later stages
  (PRICE-CRC32-X86, withdrawn and annotated by row 563), or in CENSUS-S2B. A stage figure moves and the total holds.
- S11/S12: a stage-2 attempt cited by ENV or SRC-B moves to S11 (CR4 PART FALSE); bf-214 or bf-217 cited only by SRC-A
  moves to S12.
- A span end its stage does not cite (PRICE-CRC32-X86 and bf-198; RESULTS-S2B-COMPOSE and bf-254): REFUSED, the run stops.
- A log no chain file cites (a profile or probe named only in a SURVEY): UNCITED, CR2 falls.
- SURVEY-S2B-NEXT's 51 counted something other than bf-204..254: CR6 FALSE with CR2 holding.

## LIMITS
The census classifies by the module a log built and the rows state a subset of the logs; this page reads citations. All three
are labels, not provenance records. The title rows are labels. The other 19 plain theorems stay UNMEASURED until row 924.
