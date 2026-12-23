# PREDICTIONS-CHAIN-LOGS-931 — STATUS-vir row 931: chain_logs over bf-652..659
Pinned BEFORE tools/chain_logs.py declares this chain. No Lean, no rule change. The chain is the STATUS rows' own words (rows
755, 756 and 760: the logs each names) and the module each log's header built.

## The cut, declared at the pin
Row 931 names bf-652..659 (8 logs), the run uncovered_924 lists between the hardened `_of_gen` twins' last log (chain 14,
bf-651) and c-ares A1's first (chain 8, bf-660). Every number has a log. One chain, appended after chain 37: the three rows
are the FIX-PACKET-AUDIT gaps closed over the hardened terms, each row over both pairs (c-ares and sudo), so the chain is
the campaign, not one program. Its span meets no older span: no OWNED BY line is predicted in its section.

**Chain 38, `the hardened fix-packet gaps (rows 755-760)`, span bf-652..659 (8):**

| S | stage | files | predicted logs (the row's words; the header) | n |
|---|---|---|---|---|
| 1 | fault witnesses (row 755) | RESULTS-HARDENED-RJ-1 | 652..654 ("3 logs bf-652..654"; RefuteJProbe, RefuteJ, RefuteJMutP) | 3 |
| 2 | item 5 compositions (row 756) | RESULTS-HARDENED-IJ-1 | 655..656 ("2 logs bf-655..656"; Item5J, Item5JMutB) | 2 |
| 3 | needs-domain (row 760) | RESULTS-HARDENED-NJ-1 | 657..659 ("3 logs bf-657..659"; NeedsDomainJProbe, NeedsDomainJ, NeedsDomainJMutF) | 3 |

Stage order: the RESULTS adding commits (9d3b9e1b 20:05 · 942ba5e1 20:20 · c6fe8742 20:38, 12-05) and the rows' logs agree.
Left out, declared: row 753's FIX-PACKET-AUDIT (no build, before the span: row 929's rule for row 708); row 757's packets/
PACKETS.md and HUNK-LOCS.md (no build; not top-level pages, as ERRATA-CARES in row 929; every declared stage file is
top-level); row 758's HARDENED-SUMMARY (a record of rows 735-757 across many chains, not a stage of this one); row 759 (a
tool fix, no file, no build); the three PREDICTIONS pages.

## What is read before this pin, and what is BLIND (declared)
Read: STATUS rows 754-761 in full; the header module and last `saltbuild EXIT=` of bf-648..662; the adding commits of the
top-level and packets/ files added between adb976a (row 754) and 4cf4758 (row 762); row930's stored outputs and scripts; a
census of live `len(C.CHAINS)` / `len(CHAINS)` reads in tools/ and object-NEXT887/ (below). **No stage file was opened and no
citation census of bf-652..659 was run: CL2 is BLIND.** Known from row 760's own cell: it annotated RESULTS-HARDENED-IJ-1
("Copies: … IJ-1 annotated"); whether that note names a log is not read.

## Row 930's own stored run moves (found before this pin), and its remedy
The census of live counts: every printing reader takes `--chains K` before it prints `len(...)`, and regen_930 at 37 chains
reproduced every stored run, so no other stored output prints a live count; except one written by row 930 itself:
run_930.sh line 20 runs `shim_929.py` with NO P into shim-930-unpinned.out, for CL13 (pinned equals unpinned at 37). Row
930's RESULTS ended "every stored run from here pins its reader AND every printed count", and its own script did not: a slip.
- The remedy, after the red is stored: run_930.sh passes 37 on line 20 too. LIMIT: from then on CL13 compares two pinned
  runs (it held unpinned when first run, at 37 declared, and that run is what the stored file records).
- Row 931's own run calls the shim ONCE, pinned at 38.

## Predictions
| id | what | prediction |
|---|---|---|
| CL1 | `chain_logs --chains 38` | no REFUSED; 38 sections; **in chain 38's section** no WIDE, REFUSED or OWNED BY line; with that section cut, byte-identical to row930/chain-logs-930.out |
| CL2 | chain 38 | **8 attributed, 0 UNCITED, 0 ABSENT**; per stage 3 · 2 · 3, the logs exactly as tabulated (BLIND) |
| CL3 | selftests | chain_logs `SELFTEST PASS: 5 of 5 arms` with 38 chains; census_928 2 of 2 |
| CL4 | coverage (`uncovered_924 --chains 38`) | in a declared span **980**; in none **82**: 1..50, 86, 304, 995..1020, 1063..1066 |
| CL5 | headlines (`headline_rows --chains 38`) | byte-identical to row930/headline-rows.out (no headline theorem's adding row is in 755..760) |
| CL6 | census (`census_928 --chains 38`) | first line `38 chains, 344 chain files` … `13 in no span`; population 9 (5, 7, 26, 86, 304, 1063..1066); chain 38 reads `0` in no span; `cited by two or more chains: 0`; CONTROLS yes, rc 0 |
| CL7 | late (`chain_logs_at.py 38 --late --chains 38`) | the LATE block equals row930/late-37.out's |
| CL8 | RED: run_930, sources unchanged, chain 38 declared | rc 1 (`run_930: rc 1`); of its 11 files exactly 3 differ: shim-930-unpinned.out (4 lines: E1, E2 `K=38 … --chains 38`; R1 `1..38`; R2 `K=39`, `1..38`), score-930.out (`CL13  FALSE (RECORDED HOLDS)` and `score_930: 12 of 13 HOLD; DIFFERS from RECORDED`, 2 lines), plants-930.out (the CL13 plant `flips - NOT AS NAMED` and `plants_930: 11 of 12 flip as named`, 2 lines) |
| CL9 | run_930 remedied (line 20 at P = 37) | 11 of 11 files byte-identical to row930's, rc 0 |
| CL10 | the stored runs (regen_931: regen_930's twelve, then run_930 remedied) | the twelve lines equal regen-930.out's (only row927's help.out and refusals.out differ, by the same diff), run_930 `same=11`, `regen_931: rc 0` |
| CL11 | mutants | no stored mutant output (rows 916, 918, 924, 927, 928) moves |
| CL12 | the shim at 38 | `shim_929.py 38`: 6 of 6; E1-E2 at K=38 IDENTICAL; R2 K=39 REFUSED `1..38` |

CL6's 344: 341 chain files + 3 (none of the three is in a declared chain).

## What would show this page wrong
- IJ-1's row-760 annotation naming bf-657..659 (the mirror case, rows 922/924: an earlier stage's file citing the later
  log; here written by the copy law, desk ADZ): those logs move into stage 2 (3 · 2+k · 3−k). The span check still passes if
  NJ-1 cites bf-659.
- RJ-1 citing bf-655..659 the same way, or a stage file citing an early log in 1..50 (CL6, CL7: the plain refutations'
  probes are row 709's, in chain 35's span, so a citation of them is in another span, not in none).
- CL8 moving any file but the three named, or those three by more lines than named.

## LIMITS
The rows state their logs; the headers name a module; this page reads neither file's citations. bf-1..50, 86 (LATE), 304
(LATE), 995..1020 and 1063..1066 (LATE) stay in no span.
