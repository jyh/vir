# RESULTS — test worlds for the router's branches that no world took

The predictions are `PREDICTIONS-S4-ROUTER-COVER.md`, pinned at dd303877 before the second population existed, with an addendum at 7a6c2f7e before its
last 24 worlds existed. This page scores them. No Lean file and no proved file changes.

**In one line:** the compiled router has 97 conditional jumps; its test now takes 54 of them both ways, 30 with full room and 24 with less, where it took
46 before; the other 43 are ones that no input can turn, by the reasons below.

On 192 new worlds the processor agrees with the Lean source on 192 of 192: under Rosetta 2, and on an AMD EPYC 9V45 (the job `s4-router.yml`, run
50480336251 at 60d29d97), where the table is byte-equal to the local one and the controls RC4a read the same.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| RC1 | the processor and the interpreter agree with the Lean source, 168 of 168 | **HOLDS** | 168 of 168, both |
| RC2 | 84 FAULT, 24 DONE, 60 OVF | **HOLDS** | the same |
| RC3 | 30 jumps both ways at full room, 24 more with less, 43 one way | **FALSE** | 28, 24 and 45: 685 and 690 stayed one way |
| RC4 | each of 8 jumps removed: no row of the first population changes, at least 4 of the second | **FALSE** | six as predicted; for 685 and 690 no row changed |
| RC5 | the first population's tables do not change | **HOLDS** | run s4r-005, `s4-router.sh` ends `ok` |
| RC1a | 192 of 192, and the 168 rows do not change | **HOLDS** | 192 of 192, both; the rows are byte-equal |
| RC2a | 84 FAULT, 24 DONE, 84 OVF | **HOLDS** | the same |
| RC3a | 30, 24 and 43 | **HOLDS** | the same |
| RC4a | RC4 for all 8; for 685 and 690 in class m | **HOLDS** | see the controls |

**Why RC3 was false.** The router reads three 4-byte numbers by the same formula: the magic word, the sender and the topic. The pinned page took the sums at
685 and 690 for the topic's, by their place in the listing. They are the magic word's. A run had already printed the operand there, 77 · 2^24, which
is the last magic byte, and the page was written without reading it.

## The 97 jumps
| how many | which | how it is known |
|---|---|---|
| 22 | both ways on the first population | the interpreter |
| 8 | both ways on the second: 353, 384, 386, 593, 598, 603, 685, 690 | the interpreter; on the processor, RC4a |
| 24 | both ways only with less room (the RES exits) | the interpreter, on the five worlds and rooms of the committed room run |
| 34 | one way: index checks of a literal index, 0 to 14 | the index was one value in every run |
| 2 | one way: 530 and 700, where a computed boolean is compared with 0 after a compare with 1 has failed | argued, not proved: a boolean is 0 or 1. *(Corrected 2026-12-19 after a non-author read: this row said "0 compared with a literal 0".)* |
| 5 | one way: 378, 444, 453, 459, 461 | argued on the pinned page, not proved |
| 2 | one way: 220 and 314, which ask for the 16 bytes of STACK that the test at 126 asked for before | argued, not proved |

## The controls
Each of the eight jumps is replaced by a no-op in a copy of the image (`reds_cover.py`). The first population does not see it: 0 of 1,165 rows change, for each
of the eight. The second does.

| jump | what it tests | rows of the 192 that change |
|---|---|---|
| 353 | 67 + (4 · sender + topic) overflows | 12 |
| 384, 386 | the bucket's index is below 0, or at least 87 | 32, 48 |
| 593, 598, 603 | the topic's three additions overflow | 8, 8, 8 |
| 685, 690 | two of the magic word's additions overflow | 8, 8 |

So before this row, a router without any one of these eight checks would have passed the test. The theorem did not depend on the test: `router_at` is for every
world in range.

**Run it again:** `s4-router.sh NAME WORK` makes both populations, both expected tables from the Lean source, the runs and the count of jumps. Then
`reds_cover.py RUN86 WORK`, about half a minute. `cover_router.py` takes about a second.

## Limits
- **Both ways at each jump is a small thing to ask.** It is not every path.
- **The interpreter is Python and knows only the instructions that the router uses.** It is vouched for by the status and the cells of 1,357 worlds, not by a
  proof. Where it says which way a jump went, RC4a is the check on the processor for the eight, and nothing is for the rest.
- **For the nine jumps marked "argued", what stands here is an argument** (530, 700, the five, and the two of STACK).
- The unchecked router is not run on the second population: its theorem asks for sender and topic in [0, 4). The 24 worlds of
  class m have both, but there the magic word's sum leaves the signed range, and that theorem says nothing.
- DEFLATE's 1,841 conditional jumps are not counted here *(2026-12-19, later: they are in `RESULTS-S4-DEFLATE-COVER.md`)*.
- Read by a non-author at d60e04fb (#169); a change to this page after that head is not part of that read. *(Until 2026-12-21 this line said that nobody had.)*
