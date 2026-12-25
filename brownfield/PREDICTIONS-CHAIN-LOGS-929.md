# PREDICTIONS-CHAIN-LOGS-929 — STATUS-vir row 929: chain_logs over bf-346..399
Pinned BEFORE tools/chain_logs.py declares these chains. No Lean, no rule change. The chains are the STATUS rows' own words
(rows 591, 611-613, 704, 709: the logs each names and its build counts) and the module each log's header built.

## The cut, declared at the pin
Row 929 names bf-346..399 (54 logs), the run uncovered_924 lists between m2 plain S2B's last log (chain 22, bf-345) and sudo
p1's first (chain 25, bf-400). Every number has a log (no ABSENT number). Four chains, appended after chain 31 in log order,
one per program or tool. Their spans meet no older span (bf-322..345 and bf-400..411 are the neighbours), so no OWNED BY
line is predicted anywhere. Stage order is the order of WORK (each stage file's adding commit; it agrees with log order here).
A row that built nothing is a stage only BETWEEN two stages of its program that built logs (row 926's rule):

**Chain 32, `stage-3 step profiles (rows 611-613)`, span bf-346..347 (2):** step profile 1 (row 611) RESULTS-STEP-PROFILE 346
("bf-346 EXIT=0") · weighted planner (row 612) RESULTS-WEIGHTED-PLANNER 0 (no build; it cites bf-346, which stage 1 takes)
· step profile 2 (row 613) RESULTS-STEP-PROFILE-2 347 ("bf-347 EXIT=0"). Total 2. Left out after the span: row 614 (PARKED).

**Chain 33, `#stmt_rename (row 591)`, span bf-348..349 (2):** one stage, `stmt_rename (row 591)`, RESULTS-STMT-RENAME 348..349
("bf-348 EXIT=0 … bf-349 EXIT=1"). Total 2.

**Chain 34, `sudo item 5 at L2, D6 (row 704)`, span bf-350..352 (3):** one stage, `item 5 in Lean (row 704 step 2)`,
RESULTS-SUDO-ITEM5-LEAN 350..352 ("3 builds": bf-350 green, reds bf-351, bf-352). Left out before the span: step 1's census
(RESULTS-SUDO-ITEM5, no build). ⚠️ No STATUS row names RESULTS-SUDO-ITEM5-LEAN (row 704's cell says "RESULTS-SUDO-ITEM5
(Lean)"); the file is taken by its adding commit cf980123, the next after the census's 82ac71dd: a deviation from "the
rows' words", declared.

**Chain 35, `c-ares at L2 (row 709)`, span bf-353..399 (47):**

| S | stage (row 709's step) | files | predicted logs (row 709's words) | n |
|---|---|---|---|---|
| 1 | safety (step 2) | RESULTS-CARES-SAFE | 353..361 ("9 builds (bf-353..361)") | 9 |
| 2 | p1 refuted at `\.` (step 3) | RESULTS-CARES-REFUTE | 362..365 ("4 builds"; reds bf-363..365) | 4 |
| 3 | value CV1 (step 4) | RESULTS-CARES-VALUE-1 | 366..369 ("4 builds bf-366..369") | 4 |
| 4 | value CV2 (step 4) | RESULTS-CARES-VALUE-2 | 370..376 ("7 ≤ 8 builds", bf-374 green) | 7 |
| 5 | item 5 at L2 (step 5) | RESULTS-CARES-ITEM5 | 377..382 ("6 builds bf-377..382") | 6 |
| 6 | S6a strlen + 2 (step 6) | RESULTS-CARES-SIZE-VALUE | 383..388 ("6 > 5 builds"; bf-383 the missing import) | 6 |
| 7 | S6b p1's count (step 6) | RESULTS-CARES-COUNT-VALUE | 389..391 (bf-389 green, reds R1 and R2) | 3 |
| 8 | S6c the tight room (step 6) | RESULTS-CARES-TIGHT | 392..394 (bf-392, reds R1 :51 and R2 :265) | 3 |
| 9 | S6d the relation (step 6) | DESIGN-CARES-RELATION, RESULTS-CARES-RELATION | 395..397 ("3 builds") | 3 |
| 10 | S6e the version theorem (step 6) | RESULTS-CARES-VERSIONS | 398..399 (bf-398 green, R1 bf-399) | 2 |

Total 47, 0 UNCITED, 0 ABSENT. The design note joins the stage it designs (S6d; row 926's "a price note joins the stage it
prices"). Left out: row 708 and step 1 (RESULTS-CARES-NATIVE, the extraction and T, no build, before the span); ERRATA-CARES
(object-CARES/, E1a and E1b, read beside steps 5 and 6; not a top-level file).

## ⚠️ What is NOT blind here (declared)
Read before this pin: STATUS rows 591, 611-614, 704, 705 and 709 in full; the header module of every log bf-346..399 and the
last `saltbuild EXIT=` of bf-345..349; the adding commit and time of every stage file; and **a citation census of bf-346..399
over every top-level brownfield .md by chain_logs.cites** (a scratchpad script). Its rows for this page's stage files:
STEP-PROFILE 346 · WEIGHTED-PLANNER 346 · STEP-PROFILE-2 346..347 · STMT-RENAME 348..349 · SUDO-ITEM5-LEAN 350..352 ·
CARES-SAFE 353..361 · CARES-REFUTE 362..365 · CARES-VALUE-1 356..357, 366..369 · CARES-VALUE-2 370..376 · CARES-ITEM5
377..382 · CARES-SIZE-VALUE 383..388 · CARES-COUNT-VALUE 389..391 · CARES-TIGHT 392..394 · CARES-RELATION 395..397 ·
CARES-VERSIONS 398..399 (DESIGN-CARES-RELATION cites none). **So CL2-CL5's in-span attribution is read, not predicted.**
Also read: the pre-pin controls of the two remedies below, at 31 chains (census `--chains 31` and `chain_logs_at.py 31 --late
--chains 31` byte-identical to row928's census-928.out and late-31.out; K = 26 and 19 move them; K = 0 and 32 REFUSED rc 5).
What stays blind: what these files cite OUTSIDE bf-346..399 (CL9, CL10), the selftest and every stored mutant on the new
chains (CL6, CL12, CL13), the red's exact move (CL11), and the stored runs' regeneration (CL12, CL13).

## The pin remedy (declared before the chains exist)
Two readers of every declared chain have stored runs that move when a chain covers a number they cite: census_928.py (reads
`C.CHAINS` whole) and chain_logs `--late` (late_block reads its spans over every declared chain, and late_check checks LATE
over every chain; `--chains K` bounds only the report and OWNED BY). Row 928's run_928 stores census-928.out and late-26,
late-31, late-tiers-31 made at 31 chains; bf-350, 356..357, 383..385 and 389 are LIMITs there and lie in chains 34-35.
- census_928.py accepts a leading `--chains K` (forms_925's form: it truncates `C.CHAINS` to its first K before any read).
- NEW tools/chain_logs_at.py K ARGS: chain_logs.main(ARGS) as if only its first K chains were declared (CHAINS truncated in
  place; LATE keeps only the entries naming those chains); K outside 1..len(CHAINS) REFUSED rc 5. **chain_logs.py is edited
  only by the four chains**: its usage line, refusals, --help and selftest stay byte-identical, so row927's help.out and
  refusals.out, run_928's refusals-928.out (LT5 reads its usage line) and every older mutant's anchor do not move. A flag in
  chain_logs would move all of those.
- run_928.sh passes `--chains 31` to its census call and routes its three `--late` reports through `chain_logs_at.py 31`.
  Red first: run_928 with its sources unchanged, after the chains are declared.
- Row 929's own run pins every reader at 35 (`--chains 35`, `chain_logs_at.py 35`).

## Predictions
| id | what | prediction |
|---|---|---|
| CL1 | `chain_logs --chains 35` | no REFUSED; 35 sections; no WIDE line in chains 32-35; no OWNED BY line anywhere; the first 31 sections and LIMITS byte-identical to row926/chain-logs-926.out (the four sections sit between them) |
| CL2 | chain 32 | **2 attributed, 0 UNCITED, 0 ABSENT**; per stage 1 · 0 · 1 |
| CL3 | chain 33 | **2, 0, 0**; one stage 348..349 |
| CL4 | chain 34 | **3, 0, 0**; one stage 350..352 |
| CL5 | chain 35 | **47, 0, 0**; per stage 9 · 4 · 4 · 7 · 6 · 6 · 3 · 3 · 3 · 2 exactly as tabulated |
| CL6 | selftests | chain_logs `SELFTEST PASS: 5 of 5 arms` with 35 chains (L3 and L4 read every declared chain file); census_928 2 of 2 |
| CL7 | coverage (`uncovered_924 --chains 35`) | in a declared span **956**; in none **106**: 1..50, 86, 304, 457..472, 652..659, 995..1020, 1063..1066 |
| CL8 | headlines (`headline_rows --chains 35`) | byte-identical to row926/headline-rows.out (no headline theorem's adding row is 591, 611-613, 704 or 709) |
| CL9 | census (`census_928 --chains 35`) | chains 32-35 add NO number in no span: population **9**: 5, 7, 26, 86, 304, 1063..1066; `cited by two or more chains: 0`; CONTROLS yes, rc 0 |
| CL10 | late (`chain_logs_at.py 35 --late --chains 35`) | the same three TAKEN lines (6 logs); one LIMIT line, `the block stepper: 5, 7, 26`; UNDECLARED none; `6 logs taken in 3 chains; 3 numbers a LIMIT in 1 chains` |
| CL11 | RED: run_928, sources unchanged, chains 32-35 declared | score_928 `DIFFERS from RECORDED` in exactly **7** verdicts: CS5 FALSE→HOLDS (bf-356 enters chain 35: `cited by two or more chains: 0`), CS6 HOLDS→FALSE (35 per-chain rows), LT1-LT4 HOLDS→FALSE (the LIMIT lines lose 350, 356..357, 383..385, 389), LT9 HOLDS→FALSE; the other 13 unchanged; run_928 rc 1 |
| CL11' | run_928 pinned | every file it writes is byte-identical to its row928 namesake; score_928 `14 of 20 HOLD; reproduces RECORDED`; rc 0 |
| CL12 | the other stored runs (regen_929: regen_928's ten, then run_928 pinned) | the ten lines equal regen-928.out's (rc 0, no extra file, only row927's help.out and refusals.out differ, by the same diff); run_928's line `same` on every file; `regen_929: rc 0` |
| CL13 | mutants | every stored mutant output (rows 916, 918, 924, 927, 928) regenerates inside CL12: the new chain files reach no older mutant's red set |
| CL14 | the shim's controls | at K = 35 (all) `chain_logs_at.py` prints byte-identical to chain_logs.py for `--chains 35` and `--late --chains 35`; at K = 19 `--late` runs rc 0 (LATE's entries for chains 20 and 24 dropped), and its mutant without the LATE filter is REFUSED rc 5 (`LATE names … no declared chain`); K = 0 and 36 REFUSED rc 5 |

## What would show this page wrong
- A span end its stage does not cite: REFUSED. Read above (CL2-CL5 are not blind), so a REFUSED would be a defect of the
  chain transcription, not of the rows.
- A chain 32-35 file citing a number in no declared span (CL9, CL10): the likeliest are RESULTS-STEP-PROFILE(-2) citing m2's
  plain-S2B cuts or 1..50, and the c-ares files citing a later log in 457..472 or 652..659.
- A new chain file reaching an older mutant (CL13; a seat card: row 928's LT8): a tier-2 piece in a c-ares file
  that moves L4's per-chain clause under row 927's T1-T3.
- CL11 moving more or fewer than 7 verdicts: this page's account of score_928 is wrong.

## LIMITS
The rows state a subset of the logs; the headers name a module; this page reads citations. All three are labels, not
provenance records. bf-1..50, 86 (LATE), 304 (LATE), 457..472, 652..659, 995..1020 and 1063..1066 (LATE) stay in no span.
