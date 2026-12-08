# PREDICTIONS-CHAIN-FORMS-925 — STATUS-vir row 925: a census of the citation forms and ownership shapes of chain_logs
Pinned BEFORE the census reads any chain file under any reading but the tool's own. No Lean. **No tool change in this row:**
tools/chain_logs.py is imported, never edited; the instrument is object-NEXT887/row925/forms_925.py (in this commit).

## What is censused
Over every declared chain's files (26 chains, 280 distinct files), four things chain_logs reads wrong or not at all:
- **COMMA** (a form it does not read): a list of bare numbers after one `bf-` prefix. RESULTS-S2B-SRC-A:15 is the known case
  (`bf-213, 215, 216, 218, 220–222, 224–227, 229–231 and 241`; RESULTS-CHAIN-LOGS-923).
- **SLASH** (a form it does not read): `bf-219/223`.
- **NEXT** (a shape it reads as ownership): a `**Next:**` line naming the next stage's logs before they ran
  (RESULTS-SUDO-P1-CV:39, RESULTS-SUDO-P1-X86:40; RESULTS-CHAIN-LOGS-924).
- **ADD** (a shape it reads as ownership): a correction's addendum on an earlier stage citing the later log that found it
  (RESULTS-TYPED-PROBE Addendum 2; RESULTS-LAND Addendum 1's F1).
For each: every instance, and what reading it would move. The forms are read by REWRITING nothing: their bare items are added
to the piece's citations (R1, R2). The shapes are read as CONTEXT (tier 2): a log goes to the earliest stage citing it in a
tier-1 piece; only a log no tier-1 piece cites goes to the earliest tier-2 citer (R3, R4). So a tiered reading never changes a
chain's totals. Readings: R0 (the tool) · R1 · R2 · R3 · R4 · R34 · RALL. The detectors and the PLAUSIBLE class are in the
script's docstring.

## ⚠️ What is NOT blind here (declared)
Read before this pin: RESULTS-CHAIN-LOGS-923:36-52 and RESULTS-CHAIN-LOGS-924 whole; the four known instances above
(SUDO-P1-CV:39, SUDO-P1-X86:40, TYPED-PROBE:24, :42 and its two addenda, LAND's Addendum 1). The script's `--selftest` and both
`--mutant` runs were run before the pin: they print R0 controls and fixtures only, no census figure. What stays blind: every
other instance of the four, and every figure any reading other than R0 gives.

## The instrument's controls (run before the pin, pinned as they printed)
- `--selftest`: **SELFTEST PASS: 4 of 4 arms.** S1 one fixture per form (SRC-A:15's list as quoted reads 15 logs at R1 and
  bf-213 alone at R0; `bf-213, 3 errors` reads bf-213 alone; `bf-219/223/228's` reads three at R2). S2 the pieces lose nothing:
  per file, the union of its pieces' citations equals chain_logs' own read of the whole text, in all 280 files; R0 equals the
  tool's `attribute` on all 26 chains. S3 R0's report reproduces the seven run_9xx stored outputs byte for byte. S4 a plant (an
  earlier stage's addendum and a `**Next:**` line, each citing a later stage's log) reads [3,2,0] at R0, [2,3,0] at R4, [3,1,1]
  at R3.
- `--mutant M1` (comma items dropped) reds S1 only; `--mutant M2` (every piece tier 1) reds S4 only.

## Predictions (scored on the census's own output)
| id | prediction | from |
|---|---|---|
| FC1 | COMMA: SRC-A:15 is listed with 7 items (14 bare numbers), every item PLAUSIBLE | row 923's quote |
| FC2 | SLASH: no item in a chain file names bf-219 or bf-223 (both are named only in Lean comments and PREDICTIONS-ADLER-SRC, no chain file) | row 923's record |
| FC3 | R1: chain 23 (`crc32 S2B and its infrastructure`) moves 53/4/0 → **54/3/0**: bf-216 UNCITED → `srcInRange over eCv' (row 574)` (10 → 11); no other log of chain 23 moves | row 923: every other number of that list is cited in bf- form, and S11 takes 215 … 231 |
| FC4 | R2: chain 23's UNCITED keeps bf-219, bf-223 (and bf-228) | FC2 |
| FC5 | R3: chain 25 (`sudo p1 through the B chain`) reads **1·3·1·2·1·2·2** (R0 1·5·0·1·1·4·0): bf-404 → 1, bf-405 → 2, bf-410/411 → item 5 at x86 | CS4's pin, row 705's own words |
| FC6 | R4: chain 24 (`the probes`) reads **2·3·4·0·16·1·3·0·2·3** (R0 4·3·5·0·14·0·3·0·2·3) | CS3's pin, rows 517-527's own words |
| FC7 | R34: chain 24 as FC6 and chain 25 as FC5; 0 logs T2-ONLY in chains 24 and 25 (each moved log has a tier-1 citer) | FC5, FC6 |
| FC8 | R3 and R4 leave every chain's totals as at R0 (by construction; a REFUSED would falsify it) | the tiered rule |
| FC9 | stored runs: every reading leaves run_916 … run_922 as their K reads; R1 moves run_923 and run_924; R3 and R4 move run_924 | FC3, FC5, FC6, **only if no chain in 1..22 moves** |
UNPREDICTED (measured, not scored): the number of COMMA and SLASH instances beyond FC1; NEXT and ADD instances beyond the four
known; which chains 1..22 move under any reading; T2-ONLY counts outside chains 24 and 25; price917's stored chain-logs.out
(no run script regenerates it).

## The decision, pinned before the census (no tool change in this row; a change is its own row)
- **Forms (COMMA, SLASH):** widen as an OPT-IN reading (`--forms`, with its own selftest arm; the stored runs pinned at the
  default) iff (a) a hand reading of every listed item agrees with its mechanical class (no PLAUSIBLE item that is not a log,
  no REJECTED item that is), and (b) the widened reading clears at least one UNCITED log or moves a stage figure. Else a printed
  LIMIT naming the form and its census count. Decided per form.
- **Shapes (NEXT, ADD):** tier as an OPT-IN reading iff every move it makes, read by hand from the printed citing lines, is the
  named shape (a forward pointer; a correction citing a later stage's log) and none moves a stage's OWN log away from it. Else a
  printed LIMIT with the census's figures. Decided per shape.
- **WRONG IF:** a control fails at the census run (then the census is not read); or a reading REFUSES a chain (a tiered reading
  must not change a span end's citer set).
