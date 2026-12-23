# RESULTS-CHAIN-LOGS-923 — STATUS-vir row 923, PART (b1): chain_logs over crc32's S2B chain and its infrastructure
Pinned at 2bf94a66 (PREDICTIONS-CHAIN-LOGS-923). No Lean. tools/chain_logs.py declares chain 23 as data (no rule changed);
outputs and scripts in object-NEXT887/row923/ (run_923.sh regenerates every figure below; score_923.py; plants_923.py).

**6 of 9 scored HOLD, 3 FALSE (CR2, CR4, CR6), and CR8 HOLDS by the stored runs' own diff -r: 7 of 10.** CR1-CR7, CR9, CR10
by object-NEXT887/row923/score_923.py, which exits 0 iff the run reproduces the RECORDED verdicts. RECORDED's CR2, CR4 and CR6
were read from chain_logs' first run with chain 23; CR7, CR9 and CR10 were written as the pin's HOLDS before the scorer's first
run, which reproduced them.

## The chain as measured (`--chains 23`, its section)
`crc32 S2B and its infrastructure (rows 562-580)`: span bf-198..bf-254 (57 numbers), **53 attributed, 4 UNCITED, 0 ABSENT**.
S1-S10 1 · 0 · 1 · 3 · 1 · 2 · 1 · 1 · 2 · 2 (bf-198..211) · S11 env + generic stage 3 **18** (212, 214..215, 217..218,
220..222, 224..227, 229..232, 241, 243) · S12 srcInRange over eCv' **10** (213, 233..240, 242) · S13 inst 2 (244..245) ·
S14-S17 3 · 3 · 1 · 2 (bf-246..254). UNCITED: bf-216 (Brownfield.S2B.SrcTyped), bf-219, bf-223 (attempts/SrcCvS4Prof,
-Prof2), bf-228 (attempts/SrcCvS4M1). No OWNED BY (no other chain's span meets bf-198..254).

## Scores
| id | prediction | measured | verdict |
|---|---|---|---|
| CR1 | no REFUSED; 23 sections | as predicted | HOLDS |
| CR2 | 57 attributed, 0 UNCITED, 0 ABSENT | 53 attributed, 4 UNCITED, 0 ABSENT | **FALSE** |
| CR3 | S1-S10 1 · 0 · 1 · 3 · 1 · 2 · 1 · 1 · 2 · 2, lists as tabulated | as predicted | HOLDS |
| CR4 | S11 6 · S12 26 · S13 2; PART FALSE on the sum 34 alone | 18 · 10 · 2 = 30 (12 logs at S11 not S12; 4 UNCITED) | **FALSE** |
| CR5 | S14-S17 3 · 3 · 1 · 2, lists as tabulated | as predicted | HOLDS |
| CR6 | S6..S17 sum to 51 (SURVEY-S2B-NEXT's "51 builds for rows 568–580") | 47: the four UNCITED; every number bf-204..254 has a log, so the page's 51 counts the range | **FALSE** |
| CR7 | the first twenty-two sections and LIMITS byte-identical to row 922's | identical | HOLDS |
| CR8 | run_916 (vs price917), run_918, run_920, run_921, run_922 regenerate as at the pin's control | price917 0 lines; row918 only run_918.sh; row920 only run_920.sh and headline-rows-pre.out; row921 only its three sources and red/; row922 only its three sources: the control's shape exactly | HOLDS |
| CR9 | 74 · MEASURED 55 · UNMEASURED 19; the three new single labels; 5 lines differ | as predicted | HOLDS |
| CR10 | selftests unchanged | chain_logs 5 of 5, headline_rows 3 of 3, row920_mutants 1 of 1 | HOLDS |

## Why CR2, CR4 and CR6 fell (read after the score)
- **Twelve builds at S11, not S12: the tool's printed LIMIT, not the mirror case.** Between bf-215 and bf-231 the 127th head
  built EnvCv and SrcTyped (or SrcCv) in ONE target list. RESULTS-S2B-ENV cites those builds as EnvCv's (line 35: "The earlier
  builds that elaborated EnvCv with no error (bf-215, bf-218, bf-220, bf-222, bf-226, bf-227, bf-229–231) carried EXIT=1 from
  SrcCv"; line 49: "bf-221, bf-224 and bf-225, which named EnvCv as a target"). RESULTS-S2B-SRC-A counts the same builds as
  SrcR's. A log two stages cite is counted once, at the earlier: 215, 218, 220..222, 224..227, 229..231 (12) go to S11. The
  pin read the module headers as one stage per build; these builds belong to both.
- **bf-216 is named, in a form the tool does not read.** RESULTS-S2B-SRC-A:15 lists SrcR's builds as "bf-213, 215, 216, 218,
  220–222, 224–227, 229–231 and 241": one `bf-` prefix, then bare numbers. chain_logs reads `bf-N` tokens and `bf-A..B`-style
  ranges only, so 215..241 in that list are read nowhere from that line; all but 216 are cited elsewhere in bf- form. bf-216
  (SrcTyped, EXIT=1) is written as `bf-216` nowhere under brownfield/ (git grep, 0 lines).
- **bf-219, bf-223, bf-228 are named only outside the RESULTS pages.** Their numbers appear in Brownfield/S2B/SrcR.lean's
  comments (`bf-219/223's profiles`; bf-223 only after a slash), attempts/SrcCvS4P3.lean (bf-228) and PREDICTIONS-ADLER-SRC
  (bf-219/223). RESULTS-S2B-SRC-A counts "the 12 attempts/ probes excluded" and names bf-233 … bf-240 by range; these three
  are not named there.
- So CR6's 51 is SURVEY-S2B-NEXT's count of the range bf-204..254, every number of which has a log; the citation axis finds 47.

## What this leaves (not changed in this row)
- The CITATION rule misses a comma list after one `bf-` prefix (`bf-213, 215, 216`) and a slash (`bf-219/223`). A census of
  every chain file for those two forms (which numbers they would add, and whether any stored run moves) is queued as its own
  row; the tool is unchanged here, so every stored run reads as before.
- The other 19 plain theorems (probes, rows 517-527; p1, row 705; c-ares item 5, row 722) and the L1/L2 stages (bf-92..197)
  remain UNMEASURED: row 924.

## The score's ability to fail (object-NEXT887/row923/plants-923.out)
plants_923.py rewrites ONE line of a copy and reads which verdicts MOVE against the unplanted copy (three recorded verdicts
are FALSE, so a plant may move one to HOLDS): **9 of 9 plants move exactly their named predictions** (R1 an appended REFUSED →
CR1 and CR7; R2 the predicted header → CR2; R3 CV safety reads 2 → CR3; R4 compile_x86's runs → CR5; R5 an old section's
header → CR7; R6 inst +4, the S11-S13 sum 34 → CR4 to PART FALSE and CR6; R7 thin +4 → CR5 and CR6; R8 a new label lost →
CR9; R9 a selftest arm → CR10). CR6 sums S6..S17, so a count plant there also moves the stage prediction holding it.

## LIMITS
A citation is not a provenance record; the module headers and the rows' words are labels too. The title rows are labels:
headline_rows reads crc32_x86, compile_x86 and compile_x86_proved as measured by this chain because rows 579 and 580 lie in
562-580, not because a log was shown to build them.
