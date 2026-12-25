# PREDICTIONS-CHAIN-LOGS-922 — STATUS-vir row 922, PART (a): chain_logs over the plain S2B chains of bf-255..345
Pinned BEFORE tools/chain_logs.py is changed or run on these chains. No Lean. The predictions are SURVEY-S2B-FIFTH Addendum 2's
figures and the per-stage log lists of its census (logs/s2b-stage-census.out, tools/s2b_stage_census.py, which classifies each
log by the MODULE its header built). This page scores them on a second axis: which RESULTS file CITES each log.

## The cut, declared at the pin
Row 922 is the 32 plain theorems (rows 517-722). This part takes the six chains Addendum 2's census classifies inside
bf-255..345: strlcpy, D6, X86Gen (row 583), adler, sum_copy, m2. Queued as part (b), with the reason:
- **crc32's S2B (bf-196..254)**: its span also holds the program-independent S2B infrastructure (the census's 12 INFRA logs:
  bf-198, 199, 204..206, 246..252, among them compile_x86, rows 579/580). Those stage files (RESULTS-S2B-*) cannot be assigned
  to a stage by NAME from `ls`, which is how this page picks stage files.
- **the probes (rows 517-527), p1 (row 705), c-ares item 5 (row 722) and the L1 stages (bf-92..190)**: outside bf-196..345, with
  no Addendum 2 figure; their rows' own words are the predictions there.

## ⚠️ What is NOT blind here (declared)
Read before this pin: Addendum 2 and its census output (every log number below comes from it); STATUS row 583's text (it names
bf-281, bf-299, bf-301, bf-303 and the files RESULTS-X86-GEN, -X86-GEN-2, -STMT-ID); the first line and EXIT count of bf-265,
281, 299..304, 310, 315, 317; the subject of the commit that ADDED each stage file (it gives the title rows below). No stage file
below has been opened. What stays blind: whether each stage file cites its stage's logs, and only those.

## The chains declared (appended after row 921's sixteen, in log order; nothing else in CHAINS changes)
| # | title | span | stages, in order (files by NAME from `ls`) |
|---|---|---|---|
| 17 | strlcpy plain S2B (row 585) | bf-255..270 | 0a CV0 · 0b CV · 1 TYPED · 2 STATICS · 3 SRC · 4 X86 (RESULTS-STRLCPY-*) |
| 18 | sudo D6 plain S2B (row 586) | bf-271..280 | the same six, RESULTS-SUDO-D6-* |
| 19 | X86Gen: G and #stmt_id (row 583) | bf-281..303 | step 1 RESULTS-X86-GEN · step 1b RESULTS-X86-GEN-2 · step 2 RESULTS-STMT-ID |
| 20 | adler plain S2B (row 588) | bf-282..298 | the six, RESULTS-ADLER-* |
| 21 | sum_copy plain S2B (rows 593-599) | bf-305..321 | 0a RESULTS-SUMCOPY-FCV0 · 0b CV · 1 TYPED · 2 STATICS · AllocLink RESULTS-ALLOC-LINK · 3 SRC · 4 X86 |
| 22 | m2 plain S2B, safety and value (rows 600-607) | bf-322..345 | the six, RESULTS-M2-* · value L2 RESULTS-M2-VALUE-1 · value 0b/2/4 RESULTS-M2-VALUE-2 |

Choices made here: adler's span ends at bf-298, so Addendum 2's adler 18 is read as 17 in the span plus bf-304 (a stage-3
measurement after the x86 stage) outside it; a span to bf-304 would need RESULTS-ADLER-X86 to cite bf-304, unknown. X86Gen's
span (281..303) holds adler's whole span. sum_copy's AllocLink stage (the census's "extra", bf-315/317) is placed before stage 3,
because its logs lie among stage 3's and the last stage must cite the span end. Title rows are each stage file's adding commit's
`row N` (585; 586; 583; 588; 593, 594, 595, 596, 599; 600, 607).

## Predictions
| id | what | prediction (the census's lists; `w` = withdrawn, no EXIT line) |
|---|---|---|
| CP1 | span ends | no REFUSED; 22 sections |
| CP2 | strlcpy | 0a 1 (255) · 0b 3 (256..258) · 1 1 (259) · 2 2 (260..261) · 3 7 (262..268, 265w) · 4 2 (269..270) = **16**, 0 UNCITED, 0 ABSENT. Addendum 2's 15 plus the withdrawn bf-265, predicted CITED |
| CP3 | D6 | 1 (271) · 3 (272..274) · 1 (275) · 2 (276..277) · 1 (278) · 2 (279..280) = **10** · 0 · 0 |
| CP4 | X86Gen | step 1 1 (281) · step 1b 1 (299) · step 2 4 (300..303) = **6**; **17 UNCITED** (282..298), each `OWNED BY adler plain S2B / <its CP5 stage>`; 0 ABSENT |
| CP5 | adler | 0a 1 (282) · 0b 7 (283..289) · 1 1 (290) · 2 2 (291..292) · 3 4 (293..296) · 4 2 (297..298) = **17** · 0 · 0 |
| CP6 | sum_copy | 0a 1 (305) · 0b 5 (306, 308..311; 310w) · 1 1 (307) · 2 2 (312..313) · AllocLink 2 (315, 317) · 3 4 (314, 316, 318..319) · 4 2 (320..321) = **17** · 0 · 0. Addendum 2's 16 plus bf-310, predicted CITED |
| CP7 | m2 | 0a 1 (322) · 0b 2 (323..324) · 1 1 (325) · 2 2 (326..327) · 3 6 (328..333) · 4 2 (334..335) · value L2 5 (336..340) · value 0b/2/4 5 (341..345) = **24** · 0 · 0 |
| CP8 | the first sixteen sections and LIMITS | byte-identical to object-NEXT887/row921/chain-logs-921.out: no new span meets an old one (every old span starts at bf-473 or later), so no old UNCITED line gains an owner |
| CP9 | stored runs | run_916 (vs price917), run_918, run_920 and run_921 regenerate exactly as at this pin's control (`diff -r`: price917 0 lines; row918 only run_918.sh; row920 only run_920.sh and headline-rows-pre.out; row921 only its three sources and red/) |
| CP10 | population (`--chains 22`) | 74 · MEASURED **52** · UNMEASURED **22**; by row `517 1 · 518 1 · 520 2 · 521 3 · 526 1 · 527 2 · 579 2 · 580 1 · 705 3 · 722 6`; the ten newly measured carry ONE label each: strlcpy_x86 (strlcpy), unesc_x86 (D6), compile_x86_noovf, unesc_x86_of_gen, crc32_x86_of_gen, strlcpy_x86_of_gen (X86Gen), adler_x86 (adler), sumcopy_x86 (sum_copy), unesc_m2_x86 and unesc_m2_x86_value (m2); every other line unchanged from row 921's headline-rows.out |
| CP11 | selftests | unchanged: chain_logs 5 of 5, headline_rows 3 of 3, row920_mutants 1 of 1 |

## What would show this page wrong
- A stage file citing a LATER stage's log in its span: the earliest-stage rule moves the log, a stage figure moves and the
  total holds. Likeliest where two stages share a commit (M2-CV and M2-TYPED; STRLCPY-SRC and -X86; M2-SRC and -X86) or where
  stages interleave (sum_copy: bf-307 is stage 1 between 0b's logs; bf-315/317 among stage 3's).
- A withdrawn log not cited: strlcpy reads 15 (bf-265 UNCITED) or sum_copy 16 (bf-310 UNCITED), Addendum 2's own figures.
- adler's profiles (bf-283..285, 289) cited only by SURVEY-ADLER-X86 (the census rule names it beside RESULTS-ADLER-CV): they
  read UNCITED and CP5 falls to 13 in 0b's place.
- RESULTS-STMT-ID citing adler's x86 build (bf-297; row 583 names AX2): the log is attributed in BOTH chains, X86Gen reads 7
  and 16 UNCITED. The tool does not flag a log two chains attribute; CP4's exact count does.
- A span end its stage does not cite: REFUSED, and the whole run stops (ownership reads every chain).

## LIMITS
The census classifies by the module a log built; this page reads citations. Both are labels, not provenance records. The
title rows are labels. Part (a) measures six chains; the other 22 plain theorems stay UNMEASURED until part (b).
