# PREDICTIONS-CHAIN-LOGS-926 — STATUS-vir row 926: chain_logs over the L1/L2 stages, bf-087..197
Pinned BEFORE tools/chain_logs.py declares or runs these chains. No Lean, no rule change. The predictions are the STATUS rows'
own words (rows 528-561: the logs each names and its build counts) and the module each log's header built. This page scores
them on a second axis: which RESULTS or PRICE file CITES each log.

## The cut, declared at the pin
Row 926 named bf-086..197 (112 logs), the numbers uncovered_924 lists between the probes' last log and crc32 S2B's first. Every
number there has a log in logs/ (no ABSENT number). One is not an L1/L2 log:
- **bf-086 is row 527's**: attempts/LandAllLimits.lean, built for RESULTS-TARGET-LANDALL Add. 1 (the subjects of 63b4cbf4 and
  a23522af say so). RESULTS-TARGET-LANDALL is chain 24's last stage, whose span ends at bf-085. It is the shape of adler's bf-304
  (row 922: a chain's own later log past its declared span). Widening chain 24 would move run_924, which this row must
  regenerate, so bf-086 stays in no span here, beside bf-304; both go to a later row (widen and re-pin, or a printed LIMIT).

So this row covers **bf-087..197, 111 logs**, in five chains appended after chain 26, one per program, in log order. Their
spans meet each other only at their ends and meet no older span (the older spans are bf-051..085 and bf-198 upward), so no
OWNED BY line is predicted anywhere.

Stage order is the order of WORK (each stage file's adding commit), not the row number: row 532's stepper was built before row
530's triple (row 530: "row 532 DONE, so pre-approved"). Each stage's files are the files its row's words name. A row's price
note joins the stage it prices (one row, one stage). A row that built nothing is a stage only where it lies BETWEEN two of its
program's stages that built logs; before a span's first log or after its last, it cannot be a first or last stage (the span
check needs those to cite the span's ends), so it is left out:
- left out before a span: rows 529 and 531 (SURVEY-ADLER, RESULTS-T-ADLER), 535 (SURVEY-STRLCPY, RESULTS-T-STRLCPY), 541 and
  542 (SURVEY-SUDO, RESULTS-SUDO-INTAKE, RESULTS-T-SUDO), 553 (RESULTS-T-CRC32);
- left out after a span: rows 538 (RESULTS-T-MCCENSUS, after adler's bf-131) and 552 (RESULTS-SUDO-D6-NATIVE, after D6's bf-179);
- not brownfield files: row 528 (the k7 router), rows 545, 547, 550, 551 and 559 (O95 refuter reads, seat files);
- reads taken as addenda to files already listed: rows 539, 544, 549 and 554 (none adds a file).

## ⚠️ What is NOT blind here (declared)
Read before this pin: STATUS rows 528-561 in full; the first line (module) and the last `saltbuild EXIT=` of every log
bf-086..199; the adding commit and time of every stage file below, and the subjects of the commits that added bf-086 and
RESULTS-ADLER-TRIPLE (458cca93's subject says that file scored bf-093); row 924's stored outputs, scripts and pin; row 925's
run_925.sh, the heads of forms_925.py and its outputs. No stage file below has been opened. What stays blind: whether each
stage file cites its stage's logs, and only those.

## The chains declared (appended after chain 26; nothing else in CHAINS changes)
Stage names are at most 40 characters (chain_logs prints them in a 40-column field, which score_924 reads by column).

**Chain 27, `the block stepper (row 532)`, span bf-087..092 (6):** one stage, `stepper (row 532)`, RESULTS-STEPPER: 087..092
(row 532: "ST7 6 builds"; Brownfield.Stepper 087, the red 088 and its re-drive 089, GreenStep 090/091, red 2 092). Total 6.

**Chain 28, `adler32_z at L2 (rows 530-536)`, span bf-093..131 (39):**

| S | stage (row) | files | predicted logs (from) | n |
|---|---|---|---|---|
| 1 | safety triple (row 530) | PRICE-ADLER-TRIPLE, RESULTS-ADLER-TRIPLE | 093..103 ("11 builds"), and **105** (row 530's READ-530 F3, "GreenStep green at the tip (bf-105)", taken in row 530's file: the earlier stage takes it) | 12 |
| 2 | S1 (row 533) | RESULTS-ADLER-S1 | 104 | 1 |
| 3 | value 1, len 1 (row 534) | PRICE-ADLER-VALUE, RESULTS-ADLER-VALUE-1 | 106..110 | 5 |
| 4 | value 2, len < 16 (row 534) | RESULTS-ADLER-VALUE-2 | 111..114 | 4 |
| 5 | value 3, the NMAX loops (row 534) | RESULTS-ADLER-VALUE-3 | 115..117 | 3 |
| 6 | value 4, the whole claim (row 534) | RESULTS-ADLER-VALUE-4 | 118..122 | 5 |
| 7 | value 5, the red (row 534) | RESULTS-ADLER-VALUE-5 | 123..124 | 2 |
| 8 | T --movechk, the port (row 536) | PRICE-T-MOVECHK, RESULTS-T-MOVECHK | 125..131 ("7 builds bf-125…131") | 7 |

Total 39, 0 UNCITED, 0 ABSENT. Row 534's two figures disagree by one: stage 1 "6 builds" and stages 1-4 "17 builds"
(6 + 4 + 3 + 5 = 18). This page predicts 17 holds and stage 1 reads 5: bf-105 built GreenAdlerV1 and GreenStep together, and
the earlier stage's file cites it.

**Chain 29, `strlcpy at L2 (rows 537-540)`, span bf-132..147 (16):** safety 1 (row 537) PRICE-STRLCPY-TRIPLE +
RESULTS-STRLCPY-TRIPLE-1 132..135 (4, "4 builds") · safety 2 (row 537) RESULTS-STRLCPY-TRIPLE-2 136..140 (5; "9 builds" in
all) · value V1 (row 540) PRICE-STRLCPY-VALUE + RESULTS-STRLCPY-VALUE-1 141..142 (2) · value V2 (row 540)
RESULTS-STRLCPY-VALUE-2 143..147 (5; "7 builds" in all; row 544 places Rc, bf-147, in this file). Total 16.

**Chain 30, `sudo unescape at L2: narrowed, D6 (rows 543-548)`, span bf-148..179 (32):**

| S | stage (row) | files | predicted logs | n |
|---|---|---|---|---|
| 1 | fixed safety, stage 1 (row 543) | PRICE-SUDO-TRIPLE, RESULTS-SUDO-TRIPLE-1 | 148..152 ("5 builds (2 proof + 3 reds)") | 5 |
| 2 | m2 safety, stage 2 (row 543) | RESULTS-SUDO-TRIPLE-2 | 153..155 ("3 builds") | 3 |
| 3 | the reds, stage 3 (row 543) | RESULTS-SUDO-TRIPLE-3 | 156..157 ("2 builds") | 2 |
| 4 | fixed value V1 (row 546) | PRICE-SUDO-VALUE, RESULTS-SUDO-VALUE-1 | 158..161 | 4 |
| 5 | fixed value V2 (row 546) | RESULTS-SUDO-VALUE-2 | 162..165 ("8 builds" in all) | 4 |
| 6 | D6 intake (row 548) | SURVEY-SUDO-D6, RESULTS-SUDO-D6-INTAKE | none (no build) | 0 |
| 7 | D6 safety (row 548) | RESULTS-SUDO-D6-SAFE | 166..170 ("5 builds") | 5 |
| 8 | D6 value 1 (row 548) | RESULTS-SUDO-D6-VALUE-1 | 171..173 ("3 builds") | 3 |
| 9 | D6 value 2 (row 548) | RESULTS-SUDO-D6-VALUE-2 | 174..176 ("3 builds") | 3 |
| 10 | D6 reds (row 548) | RESULTS-SUDO-D6-REDS | 177..179 ("3 builds") | 3 |

Total 32, 0 UNCITED, 0 ABSENT.

**Chain 31, `crc32_z at L2 (rows 555-561)`, span bf-180..197 (18):** safety (row 555) RESULTS-CRC32-TRIPLE 180..184 (5,
"5 builds (probe bf-180, paren red bf-181)") · value (row 556) RESULTS-CRC32-VALUE 185..190 (6, "bf-185..190") · native check
(row 560) RESULTS-CRC32-NATIVE 0 · T global: the original (row 557) RESULTS-T-GLOBAL 191 (1, "first build") · T --movechk-join
(row 558) RESULTS-T-MOVECHK-DUP 0 · the probed term (row 561) RESULTS-CRC32-MC 192..197 (6, "6 builds"). Total 18.

## run_925 is pinned at its own K (the remedy, declared before the chains exist)
Every chain_logs run stored so far is `--chains K` with K <= 26, so appending chains moves none of them. run_925 is different:
forms_925.py and extra_925.py read `C.CHAINS` whole (the census header counts chains and files; sections A, B, B2 and C walk
every declared chain; its selftest's S2 walks them too), and score_925 scores figures summed over them. So run_925 WILL move
once chains 27-31 exist. The remedy follows rows 918 and 921 (a stored run pinned at the K it was written at): forms_925.py
and extra_925.py accept a leading `--chains K` (it truncates `C.CHAINS` to its first K before anything reads it; absent, they
read every chain, as now), and run_925.sh passes `--chains 26` to every forms_925 and extra_925 call. Red first: run_925 with
its sources unchanged, after the chains are declared.

## Predictions
| id | what | prediction |
|---|---|---|
| CL1 | the run (`--chains 31`) | no REFUSED; 31 sections; no WIDE line in chains 27-31; no OWNED BY line anywhere |
| CL2 | chain 27 | **6 attributed, 0 UNCITED, 0 ABSENT**; one stage, 087..092 |
| CL3 | chain 28 | **39 attributed, 0 UNCITED, 0 ABSENT**; per stage 12 · 1 · 5 · 4 · 3 · 5 · 2 · 7 exactly as tabulated (bf-105 at stage 1) |
| CL4 | chain 29 | **16 attributed, 0 UNCITED, 0 ABSENT**; per stage 4 · 5 · 2 · 5 |
| CL5 | chain 30 | **32 attributed, 0 UNCITED, 0 ABSENT**; per stage 5 · 3 · 2 · 4 · 4 · 0 · 5 · 3 · 3 · 3 |
| CL6 | chain 31 | **18 attributed, 0 UNCITED, 0 ABSENT**; per stage 5 · 6 · 0 · 1 · 0 · 6 |
| CL7 | the rows' build figures | row 532's 6 = chain 27; row 530's 11 = stage 1 less bf-105; row 534's stages 1-4 "17" = 5 + 4 + 3 + 5 (its stage-1 "6" FALSE by one, bf-105); row 536's 7; row 537's 4 and 9; row 540's 7; row 543's 5, 3, 2; row 546's 8; row 548's 5, 3, 3, 3; row 555's 5; row 556's 6; row 557's 1; row 561's 6 |
| CL8 | the first 26 sections and LIMITS | byte-identical to object-NEXT887/row924/chain-logs-924.out |
| CL9 | stored runs 916-924 | each regenerates exactly as at this pin's control (`diff -r`: price917 0 lines; rows 918-924 only their run scripts and other sources, and row920's headline-rows-pre.out, as row 924 recorded) |
| CL10 | RED: run_925, sources unchanged, chains 27-31 declared | census-925.out's line 1 reads `forms_925: 31 chains` and the run does NOT regenerate; section D (the stored runs, each at its own K) byte-identical |
| CL10' | run_925 pinned at `--chains 26` | regenerates exactly: `diff -r` shows only its sources (forms_925.py, extra_925.py, run_925.sh, score_925.py, plants_925.py and the two pin-time receipts); score_925 `7 of 9 HOLD; reproduces RECORDED` |
| CL11 | population (`headline_rows --chains 31`) | byte-identical to row924/headline-rows.out: 74 · MEASURED 74 · UNMEASURED 0 (no headline theorem's row lies in 528-578, so the new titles label nothing) |
| CL12 | coverage (uncovered_924's reading at 31 chains) | in a declared span **902**; in none **160**: 1..50, 86, 304, 346..399, 457..472, 652..659, 995..1020, 1063..1066 |
| CL13 | selftests | chain_logs 5 of 5, headline_rows 3 of 3, forms_925 `--chains 26 --selftest` 4 of 4 |

## What would show this page wrong
- A span end its stage does not cite: REFUSED, the run stops. The weakest ends: bf-087 (the library build Brownfield.Stepper,
  before any proof), bf-131 (MovechkStatement), bf-132 (GreenStrlcpy1's first, failing build), bf-148, bf-179 (RefuteD6MutB).
- An EARLIER stage file citing a later log (the census-925 shapes: a correction's addendum, a `Next` line). Likeliest: the
  stage-1 files of each chain, which carry the reads taken later (RESULTS-ADLER-TRIPLE citing bf-129, adler_safe re-closed on
  the probed term; RESULTS-STRLCPY-TRIPLE-2 Add. 1 citing a value log; PRICE-SUDO-TRIPLE or RESULTS-SUDO-TRIPLE-1 citing stage
  3's reds); a no-build stage (D6 intake, the crc32 native check, T --movechk-join) citing a later log of its program.
- bf-105 NOT cited by RESULTS-ADLER-TRIPLE (stage 1 11, value 1 6: row 534's "6 builds" holds and its "17" fails).
- A log built and never named in its file: UNCITED. Likeliest: the statement checks bf-110, 114, 121, 131, the probes bf-093,
  099, 186, and bf-089 (a re-drive).
- CL10 green before the remedy: the census does not read every chain, and this page's account of forms_925 is wrong.

## LIMITS
The rows state a subset of the logs; the headers name a module; this page reads citations. All three are labels, not
provenance records; the title rows are labels. bf-001..050, bf-086, bf-304 and the other uncovered runs stay in no chain.

## Addendum 1 (2026-12-07 23:08 PST; after the chains were declared and the stored runs re-run, BEFORE the second remedy; the predictions above are unchanged)
Chains 27-31 were declared as data (the rule unchanged); `--chains 31` ran (no REFUSED); run_925 ran red with its sources
unchanged (census line 1 `forms_925: 31 chains, 317 distinct chain files, 12510 lines`; census-925.out and extra-925.out
move; section D byte-identical; score_925 still reproduces RECORDED), then green under the pinned `--chains 26`. Then every
stored run was re-run:
- **run_924 does NOT regenerate: CL9 is FALSE as pinned.** Its uncovered-924.out moves (one line: `26 chains … in a declared
  span 791; in none 271` → `31 chains … 902; in none 160`). object-NEXT887/row924/uncovered_924.py reads `C.CHAINS` whole,
  as forms_925 does; this page named forms_925 and missed it. A search of every object-NEXT887 and tools script for `CHAINS`
  finds no other whole read (score_922's `CHAINS` is its own table; headline_rows slices at its K).
- The remedy, pinned here before it is written, is row 925's: uncovered_924.py accepts a leading `--chains K` (it reads the
  first K declared spans; absent, every chain, as now) and run_924.sh passes `--chains 26`. Red first: the run above.
- **CL9'** (replaces CL9 for the scoring run): with the remedy, run_916..run_924 each regenerate exactly as at the control
  (`diff -r` only their sources, row920's headline-rows-pre.out, and price917 0 lines).
- Row 926's own run passes `--chains 31` to every reader, uncovered_924's included, so the next chain moves none of it.
