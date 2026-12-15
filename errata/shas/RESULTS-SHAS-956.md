# RESULTS — two census arms (row 956)

The predictions are `PREDICTIONS-SHAS-956.md`, pinned in this branch's first commit (1715e8c3), before the tool changed. The
tool change and the new `KNOWN-SHAS.tsv` are one commit (86d9338d). The census's header says what CHECK and the KNOWN cite
count mean.

## The runs
The run shape is the one in `RESULTS-SHAS-955.md` ("The run"), with the tool at 86d9338d and without `--forge` (row 955
measured FORGE 0 for the same 40 PRIVATE rows).

| rev | KNOWN | tokens | PUBLIC | MAPPED | MARKED | CHECK | HASH | PRIVATE | NOWHERE | unknown (PRIVATE + CHECK) | rc |
|---|---|---|---|---|---|---|---|---|---|---|---|
| e93f5bbd, outside `errata/shas/` | none | 1,749 | 1,155 | 212 | 67 | 27 | 39 | 40 | 209 | 40 + 27 | |
| e93f5bbd, every file | none | 1,766 | 1,168 | 212 | 70 | 28 | 39 | 40 | 209 | 40 + 28 | 1 |
| 86d9338d | `KNOWN-SHAS.tsv` | 1,770 | 1,172 | 212 | 70 | 28 | 39 | 40 | 209 | 0 + 0 | 0 |
| 86d9338d | header only | 1,770 | 1,172 | 212 | 70 | 28 | 39 | 40 | 209 | 40 + 28 | 1 |

From e93f5bbd to 86d9338d, the 4 new tokens are PUBLIC cites in the predictions page. Under row 955's tool, e93f5bbd read
MARKED 98 (94 outside); 28 of those rows now read CHECK.

## The predictions, scored
- **PC1 HOLDS.** 27 CHECK rows outside `errata/shas/`, and MARKED there falls from 94 to 67. PUBLIC, MAPPED, HASH, PRIVATE
  and NOWHERE do not move.
- **PC2 HOLDS.** 1 CHECK row on this directory's pages: `RESULTS-SHAS-955.md:64`, Addendum 1's first cite in its LOW 1 bullet.
  Its other 3 MARKED rows stay MARKED. *(2026-12-09, row 957: that row is line 64 at 86d9338d, where it was counted, and line
  65 from 14950a47 on, which adds a line above it.)* *(2026-12-14, row 959: line 72 from 1a98f6b5 on, after row 958's
  seven-line insertion in "The run", and line 74 after row 959's sentence beside that insertion. A line number moves with
  every line added above it, so read the row by its place: the first cite in Addendum 1's LOW 1 bullet, the only CHECK row
  on that page. Found by a non-author read of #155, its LOW 1.)*
- **PC3 HOLDS.** Every one of the 28 rows shares a mark that names its sha:
  - RESULTS-6.md, 7 rows. On lines 16 and 17, each `--base`/`--ext` pair is followed by "neither sha resolves at a public
    forge". Line 92's 2026-12-08 note names all three shas. Line 16's first cite repeats the sha that its pair's mark names.
  - errata/ERRATA-DECLARATIONS.md, 20 rows (lines 56-59). This is D-E5's own list. Its paragraph says no ref of jyh/metaprl
    reaches the eleven commits.
  - RESULTS-SHAS-955.md, 1 row: a pair that shares one mark.
  The read found 0 cites whose mark was meant only for another cite. Each key's label in `KNOWN-SHAS.tsv` says which case it
  is.
- **PC4 HOLDS.** With `KNOWN-SHAS.tsv` at 86d9338d: rc 0, 0 unknown. With a header-only copy: rc 1, 68 unknown (40 PRIVATE +
  28 CHECK).
- **PC5 FAILED by one.** The plant reads rc 1, as predicted, but with 2 unknown rows, not 3. Line 46's first cite of the tools
  sha is MARKED, because its 2026-12-09 mark follows it, so the key had 1 PRIVATE row, not 2. The plant's own output in
  `RESULTS-SHAS-955.md` Addendum 1 already listed 2 PRIVATE rows. Each now reads "its KNOWN row counts 1 cites; the census finds
  2". Under row 955's tool the same plant read rc 0.
- **PC6 FAILED as worded, twice.**
  - 21 arms, not 20. K4 (a KNOWN row with no count reads UNKNOWN) was added after the pin. The pinned design names that
    behaviour, but no pinned arm ran it.
  - The first mutant run read 12 run, 11 killed, 10 as pinned. Row 955's M3 was VOID, because its span moved when the loop
    began naming the unit's tokens once. M1 (no mark) also failed A15 and K3, which both carry a mark. M3's span and M1's pin
    were updated in `mutants_955.py`, and then 12 of 12 were killed as pinned. M11 and M12 failed exactly their pinned arms on
    the first run.

## Stability
The selftest ran 10 times: 21 arms, 0 failed, 0 skipped, each time. `mutants_956.py` ran 3 times: 12 of 12 as pinned, each
time. The writing-stamp census at 86d9338d: rc 0, 493 tokens, 0 unknown-flagged.

## Limits
- CHECK looks only at the nearest mark. A mark that closes one cite and sits just before the next, with no token between them,
  is taken as the next cite's mark. RESULTS-6.md:91's "(i) repair" cite reads MARKED by the mark of the cite before it. Line
  92's note names that sha, so the reader is told.
- A KNOWN count covers PRIVATE and CHECK rows only. A later cite with its own mark does not change it. An edit that moves a
  cite between MARKED and PRIVATE or CHECK makes the key UNKNOWN until its count is derived again.
- Labels are read by eye. The census checks only that each key and its count match.
- *(2026-12-09, row 957.)* As built here, the foreign-token test read only the text between a token and its nearest mark, so
  the sha inside a `local <sha>` mark never made its neighbour CHECK. Row 957 also reads the mark itself, and
  `RESULTS-SHAS-957.md` says what moved (no row in the tree).
