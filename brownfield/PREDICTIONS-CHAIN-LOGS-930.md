# PREDICTIONS-CHAIN-LOGS-930 — STATUS-vir row 930: chain_logs over bf-457..472
Pinned BEFORE tools/chain_logs.py declares these chains. No Lean, no rule change. The chains are the STATUS rows' own words
(rows 724-730: the logs each names and its build counts) and the module each log's header built.

## The cut, declared at the pin
Row 930 names bf-457..472 (16 logs), the run uncovered_924 lists between c-ares item 5 at x86's last log (chain 26, bf-456)
and c-ares item 5 hardened's first (chain 11, bf-473). Every number has a log (no ABSENT number). Two chains, appended after
chain 35 in log order, one per program or tool. Their spans meet no older span, so no OWNED BY line is predicted in their
sections. A row's price note joins the stage it prices (row 926's rule; T --movechk's stage, row 536, is the precedent for
a T change). PREDICTIONS pages are not stage files (no declared chain lists one).

**Chain 36, `c-ares item 5 at x86 grounded (rows 724-729)`, span bf-457..469 (13):** the closed witnesses and the main sides
of row 722's x86 theorems.

| S | stage | files | predicted logs (the row's words; the header) | n |
|---|---|---|---|---|
| 1 | size witness (rows 724-725) | PRICE-BROWNFIELD-X86-WITNESS, RESULTS-CARES-SIZE-X86-WIT | 457..459 (row 725: "bf-457 red unplanned", "bf-458 green", "bf-459 the pinned red"; X86WitZv ×2, X86WitZvMutW) | 3 |
| 2 | versions witness (row 727) | RESULTS-CARES-VERSIONS-X86-WIT | 460, 461, 463 (row 727: bf-460 maxRecDepth, bf-461 green, the red bf-463; "3 logs of 6") | 3 |
| 3 | size main side (row 728) | PRICE-CARES-SIZE-X86-MAIN, RESULTS-CARES-SIZE-X86-MAIN | 462, 464, 465 (row 728: "3 logs"; X86MainZv ×2, X86MainZvMutK) | 3 |
| 4 | versions main side (row 729) | RESULTS-CARES-VERSIONS-X86-MAIN | 466..469 (row 729: "4 logs", bf-467 red; X86MainEvProbe, X86MainEv ×2, X86MainEvMutF) | 4 |

Stage order is the order of WORK: each stage's RESULTS adding commit (04f7f8e8 · f0ee2be1 · e1daff79 · 313d917c) and each
row's first log agree. ⚠️ One file disagrees, declared: PRICE-CARES-SIZE-X86-MAIN (3a7af0e1, 12-05 10:17) was added before
RESULTS-CARES-VERSIONS-X86-WIT (f0ee2be1, 10:29): row 728 was priced while row 727's object waited unbuilt, and the two
rows' builds interleave (bf-462 is row 728's measurement build, between row 727's green bf-461 and its red bf-463). Row 726
(PRICE-T-TRUST) sits inside the title's row range and belongs to chain 37: the range is a label (headline_rows reads it).

**Chain 37, `T --poison-join (row 730)`, span bf-470..472 (3):** one stage, `T --poison-join (rows 726, 730)`, files
PRICE-T-TRUST (row 726's price; row 730's measured first is its ADDENDA 1-2) and RESULTS-T-POISONJOIN, logs 470..472 (row 730:
the S2-B checker refused a `--poison` term, the diagnostic swap read true, "T's own --poison-join … term reads TRUE at the
checker (bf-472)"; HardenZvProbe, -2, -3 at EXIT 1, 0, 0). Total 3.

Left out: row 732's PRICE-HARDENED-CHAIN (12-05 10:54, after bf-472): the price of chain 11, which is declared (adding a file
to it would move its figures and every stored run over it); row 733 (no file, no build); row 724's HEADLINES-BROWNFIELD-X86.tsv
(an instrument list, no log); the five PREDICTIONS pages of rows 725-730.

## What is read before this pin, and what is BLIND (declared)
Read: STATUS rows 722-734 in full; the header module and last `saltbuild EXIT=` of bf-455..474; the adding commit and time of
every top-level file added between 3ff6128 (row 722) and e013fd3c (row 732); row929's stored outputs (chain-logs, census,
late-35, uncovered, headline-rows, shim) and its scripts; shim_929's remedy controls (below). **No stage file of chain 36 or
37 was opened, and no citation census of bf-457..472 was run: unlike row 929, CL2 and CL3's in-span attribution is BLIND.**

## A gap in row 930's own cell, and the pin remedy (declared before the chains exist)
Row 930's cell says run_929 is already pinned at 35. It is not wholly: shim_929.py reads `n = len(CHAINS)` live and prints
it (E1, E2: `K=35 … --chains 35`; R1, R2: `1..35`, `K=36`), so appending chains moves the stored shim-929.out. score_929's CL14
reads only the last line (`6 of 6 hold`), so its verdicts cannot see the move; regen's byte comparison can.
- shim_929.py takes an optional leading P: every child runs as if only the first P chains were declared
  (`chain_logs_at.pin(P)` before its target; the direct tool as `chain_logs.main` on that pinned module, the shim by
  `runpy`, the L2 mutant after the same prelude); with no P, unchanged. Its LIMIT, in its docstring: pinned, E1-E2 hold by
  construction, and L2 needs P ≥ 20.
- Pre-pin controls at 35 chains: no P and P = 35 each byte-identical to row929/shim-929.out, rc 0; P = 19 moves exactly the
  K lines (E1, E2, R1, R2) and L2 (NOT AS NAMED, 5 of 6: the arm is unreachable below 20), so the pin binds; `x` and two
  arguments print usage, rc 2.
- After the chains are declared and the red is stored, run_929.sh passes 35 to shim_929. Row 930's own run passes 37.

## Predictions
| id | what | prediction |
|---|---|---|
| CL1 | `chain_logs --chains 37` | no REFUSED; 37 sections; **in chains 36-37's sections** no WIDE, REFUSED or OWNED BY line; the output with those two sections cut is byte-identical to row929/chain-logs-929.out (the 141 OWNED BY lines of chains 3, 8, 9, 16, 19 stand as they were) |
| CL2 | chain 36 | **13 attributed, 0 UNCITED, 0 ABSENT**; per stage 3 · 3 · 3 · 4, the logs exactly as tabulated (BLIND) |
| CL3 | chain 37 | **3, 0, 0**; one stage 470..472 (BLIND) |
| CL4 | selftests | chain_logs `SELFTEST PASS: 5 of 5 arms` with 37 chains (L3, L4 read every declared chain file); census_928 2 of 2 |
| CL5 | coverage (`uncovered_924 --chains 37`) | in a declared span **972**; in none **90**: 1..50, 86, 304, 652..659, 995..1020, 1063..1066 |
| CL6 | headlines (`headline_rows --chains 37`) | byte-identical to row929/headline-rows.out (no headline theorem's adding row is in 724..730) |
| CL7 | census (`census_928 --chains 37`) | its first line reads `37 chains, 341 chain files` and `13 in no span`; population **9** (5, 7, 26, 86, 304, 1063..1066); chains 36 and 37 read `0` in no span; `cited by two or more chains: 0`; CONTROLS yes, rc 0 |
| CL8 | late (`chain_logs_at.py 37 --late --chains 37`) | the LATE block's six lines equal row929/late-35.out's (three TAKEN, the block stepper's LIMIT, UNDECLARED none, `6 logs taken in 3 chains; 3 numbers a LIMIT in 1 chains`) |
| CL9 | RED: run_929, sources unchanged, chains 36-37 declared | rc 0; of its 10 files only shim-929.out differs, and it equals the stored file with exactly 4 lines rewritten (E1, E2 `K=35`/`--chains 35` → 37; R1 `1..35` → `1..37`; R2 `K=36` → `K=38`, `1..35` → `1..37`); score-929 still `14 of 15 HOLD; reproduces RECORDED` |
| CL10 | run_929 pinned (`shim_929.py 35`) | 10 of 10 files byte-identical to row929's, rc 0 |
| CL11 | the stored runs (regen_930: regen_929's eleven, then run_929 pinned) | the eleven lines equal regen-929.out's (only row927's help.out and refusals.out differ, by the same diff), run_929's line `same=10`, `regen_930: rc 0` |
| CL12 | mutants | no stored mutant output (rows 916, 918, 924, 927, 928) moves: the new chain files reach no older mutant's red set |
| CL13 | the shim at 37 | `shim_929.py 37` and `shim_929.py` (no P) byte-identical, 6 of 6: E1-E2 at K=37 IDENTICAL, R2 K=38 REFUSED `1..37` |

## What would show this page wrong
- A REFUSED span end: a first or last stage that does not cite its end (bf-457, 469, 470, 472). The likeliest: bf-470 cited
  by no stage file (PRICE-T-TRUST's addenda may name the probe file, not the log), or bf-466 (row 729's probe, built before
  its pin) cited only by its PREDICTIONS page.
- An earlier stage citing a later log as context (the mirror case, row 922): RESULTS-CARES-VERSIONS-X86-WIT naming bf-462
  (S2 4, S3 2), or RESULTS-CARES-SIZE-X86-WIT's "Row 728 owes it" carrying a later addendum with bf-464.
- A WIDE line: a witness page quoting a census population (RESULTS-CARES-VERSIONS-X86 quoted bf-196..bf-456, row 924).
- A number in no span (CL7, CL8): PRICE-T-TRUST's tally over six programs citing an early T log in 1..50, or
  PRICE-BROWNFIELD-X86-WITNESS citing row 521's or an earlier log under 51.
- A new chain file reaching an older mutant (CL12), or shim_929's pin moving any line at P = 35 (CL10).

## LIMITS
The rows state their logs; the headers name a module; this page reads neither file's citations. All three are labels, not
provenance records. bf-1..50, 86 (LATE), 304 (LATE), 652..659, 995..1020 and 1063..1066 (LATE) stay in no span.
