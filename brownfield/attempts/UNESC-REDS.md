# Row 543 stage 1 (PREDICTIONS-SUDO-TRIPLE-1 SU5): the three reds, pinned to their lines AFTER the green (bf-149) and BEFORE any run

Each mutant is Brownfield/GreenUnesc1.lean at the green with ONE line changed (`diff` shows one line), built as an audit
(`bash logged-build.sh bf-NNN attempts/UnescMutRk.lean`, P2). The author's expectation, written before the run:

| red | the line | expected |
|---|---|---|
| R1 | u8 :121, `clear hsz;` before block 10 | **ONE error, at :122** (`exact jU (H1 htl _)`). `vrunV` stops at block 10's to-probe load on user_args (`ldR` needs t < Lu, and only hsz links D to Lu). 0 errors in any other declaration. |
| R2 | u1 :160, hb1 not derived (`skip`) | **TWO errors, at :163 and :165**, each `Unknown identifier hb1` (hok1's `exact hb1 hkz`, and hz2's `noz_succ hz1 hb1`). **This is a NAMING red** (evidence's READ-540 N1): it shows the skip path's discharge NAMES the term's `from[1] != 0` Boolean, not that safety NEEDS it. The need is stage 3's refutation of m1 (the fix without that test) on W1. |
| R3 | u1 :139, hoL not derived (`skip`) | **ONE error, at :141** (`refine ite_cases …` after block 1). `vrunV` stops at block 1's load of `*from` (`ldL` needs o < Lf, which only hnul with NoZ gives), and the rest of that step is not elaborated. |

SU5 as pinned names the steps. These are the lines they map to.
