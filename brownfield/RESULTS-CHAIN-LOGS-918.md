# RESULTS-CHAIN-LOGS-918 — STATUS-vir row 918: the measured logs of seven more proved chains (no Lean)
Against PREDICTIONS-CHAIN-LOGS-918 (pinned a3e59b3c, before the tool was extended or run). **11 of 11 HOLD.**
Outputs in object-NEXT887/row918/; `bash object-NEXT887/row918/run_918.sh OUT` (from brownfield/) regenerates them, and
`diff -r` with that directory differs in run_918.sh only (checked twice: a first run whose outputs were stored, a second
compared).

## Scores
| id | verdict | measured |
|---|---|---|
| CL1 | **HOLDS** | rc 0, no REFUSED: each of the seven spans' ends is cited by its first and last stage |
| CL2 | **HOLDS** | sudo trio hardened, bf-580..611: 32 · 0 UNCITED · 0 ABSENT |
| CL3 | **HOLDS** | strlcpy hardened, bf-612..622: 11 · 0 · 0 |
| CL4 | **HOLDS** | adler hardened, bf-623..635: 13 · 0 · 0 |
| CL5 | **HOLDS** | crc32 hardened, bf-636..649: 14 · 0 · 0 |
| CL6 | **HOLDS** | c-ares A1, bf-660..690: REL 2 + COUNT 3 + VERSIONS 2 = 7 · J 3 · X86J-1 2 + X86J-2 2 = 4 · X86J-3 6 = 20 · 11 UNCITED · 0 ABSENT |
| CL7 | **HOLDS** | sudo B1, bf-667..695: VALUE 3 · J 4 · X86J-1 2 + X86J-2 2 = 4 · X86J-3 5 = 16 · 13 UNCITED · 0 ABSENT |
| CL8 | **HOLDS** | 24 `OWNED BY` lines: each of A1's 11 (bf-667..669, 673..680) by sudo B1, each of B1's 13 (bf-670..672, 681..690) by c-ares A1 |
| CL9 | **HOLDS** | W twin, bf-884..940: 0A 1 · R 2 · L2 S1 4 · S2 2 · S3 8 · S4 3 · x86 S12 2 · x86 S3 14 · X1/X2 5 · witness 12 · main 4 = 57 · 0 · 0 |
| CL10 | **HOLDS** | the new output's first 68 lines (row 916's three chains) `cmp` 0 with price916/chain-logs.out's lines before its LIMITS; 0 of the c-ares whole's 28 UNCITED read OWNED BY; the LIMITS lines `cmp` 0 |
| CL11 | **HOLDS** | selftest 5 of 5; tools/row918_mutants.py: M11 (no owner lookup) reds L5 only, rc 1 |

## The table (every chain the tool now declares)
| chain | span | logs | UNCITED | ABSENT |
|---|---|---|---|---|
| musl v1.1.2 (row 916) | bf-941..994 | 54 | 0 | 0 |
| musl M2 (row 916) | bf-1021..1062 | 42 | 0 | 0 |
| c-ares whole (row 916) | bf-696..873 | 146 | 28 (none owned by a declared chain) | 4 |
| sudo trio hardened (row 745) | bf-580..611 | 32: D6 10 (2 · 2 · 4 · 2), p1 9, versions 2, m2 8, grounded 3 | 0 | 0 |
| strlcpy hardened (row 746) | bf-612..622 | 11: 0 2 · 1+2 and 3 4 · 4a 2 · grounded 3 | 0 | 0 |
| adler hardened (row 748) | bf-623..635 | 13: 3 · 4 · 2 · 4 | 0 | 0 |
| crc32 hardened (row 750) | bf-636..649 | 14: 4 · 4 · 3 · 3 | 0 | 0 |
| c-ares A1 (rows 762-773) | bf-660..690 | 20 | 11, all sudo B1's | 0 |
| sudo B1 (rows 766-774) | bf-667..695 | 16 | 13, all c-ares A1's | 0 |
| W twin (rows 819-831) | bf-884..940 | 57 | 0 | 0 |
The per-stage figures of the four hardened chains were not predicted (their rows state totals only); they are measured here.

## Beyond the predictions (readings, not scored)
- **The W twin is a fourth template of PRICE-CJSON's shape** (0A, R, L2 S1-S4, x86 S12 · S3 · X1/X2, witness, main). Under
  PRICE-CJSON's pinned rule ([cheapest, costliest] template per stage), adding it would move two stages: L2 S2's floor from 3
  to 2 and main's ceiling from 3 to 4; every other W figure lies inside the three-template range. The price would read 48–152,
  not 49–151. **Not a re-price:** the rule's templates were pinned at row 916; this is the reading a later price can take.
- The hardened chains of the earlier programs are short (11–14 logs each for one program; 32 for the sudo trio of three programs
  and a version theorem), against 42–146 for the chains built through L2 S1-S4 and the x86 S3 stage. Each followed a plain
  chain of the same program (rows 530-588), so its figure is not that of a first proof of a program.
- c-ares A1 and sudo B1 ran interleaved: every one of the 36 logs bf-660..695 is attributed to exactly one of the two (20 + 16);
  neither chain's files cite a log the other owns.

## Tool changes
- tools/chain_logs.py: seven chains after row 916's three; `OWNED BY` on an UNCITED log another chain attributes; `--chains K`
  (the first K chains; ownership still read over all). Selftest L5.
- object-NEXT887/price916/run_916.sh calls `--chains 3`, so it still regenerates price917/ exactly (`diff -r` rc 0; row 917
  moved its comparison from price916/ to price917/). Without it, chain-logs.out would carry 145 lines against the stored 71.
- NEW tools/row918_mutants.py (row916_mutants' runner; tools/row916_mutants.py itself unchanged, its output within run_916 equal).

## Not measured here (unmeasured, not zero)
The plain chains of crc32, adler, strlcpy and D6 (rows 530-588, interleaved with each other); sum_copy hardened (row 743);
c-ares item 5 hardened (rows 734, 735, 738, 739); the plain headlines' grounding (row 744). Each is a proved chain in
HEADLINES-BROWNFIELD-X86(-HARDENED).tsv. The OWNED BY label makes the interleaved plain chains declarable.

## LIMITS
The tool's own (printed): a citation is not a provenance record; a log two stages cite is counted once, at the earlier; spans
are declared, their ends checked; no cost per log is read. The predictions are the closing rows' figures, each of which equals
its span's length: a row's figure that counted a span rather than a census would read UNCITED here, and none did.
