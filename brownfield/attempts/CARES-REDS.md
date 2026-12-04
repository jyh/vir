# Row 709 step 2 (PREDICTIONS-CARES-SAFE CS5): the three reds, pinned to their lines AFTER the green (bf-358) and BEFORE any run

Each mutant is Brownfield/GreenCaresSafe.lean at the green (bf-358) with ONE line changed (`diff` shows one line), written by a
script with an anchor that must match, and built as an audit (`PRIO=P2 ./logged-build.sh bf-NNN attempts/CaresMutRk.lean`). The
author's expectation, written before the run:

| red | the line | expected |
|---|---|---|
| R1 | d16 :175, `clear htL;` before block 18 | **ONE error, at :176** (`exact jC (H19 _) rfl rfl`). `vrunV` stops at block 18's movechk probe of q0[t], the first access of q0 (a load needs t < Lq, and in d16 only htL, hroom's consequence, gives it). |
| R2 | d8 :198, `clear hz0` after hpz' is derived | **ONE error, at :216** (block 12's lookahead: `exact hb1 hz0`, `Unknown identifier`). **A NAMING red**, as row 543's R2: it shows hzero is what gives p + 1 < z at the escape's lookahead, not that the stepper stops there. hpz' (p < z, derived before the clear) still carries blocks 9–11 and 15's re-entry. |
| R3 | d19's H25 :143, `clear htp h3` in place of `have htL` | **ONE error, at :145** (`refine goC 26 …`). `vrunV` (:144) stops at block 25's movechk probe of q0[t], since nothing left in H25 links t to p (htp at p and h3 at p' are both gone; hroom, h1, h2 alone bound p', not t). |

**0 errors in any other declaration**, in each. A disclosure: the script that wrote the mutants printed `:146` as R3's expected
line (its `i + 3`); reading the file, the stalled `vrunV` is :144 and the next step is :145, which is what is pinned here.

**How CS5's words map to these lines.** CS5 said R1 is "hroom not passed to the outer loop's lemma, so it stops at block 18's
movechk probe": in this proof hroom reaches block 18 only as d16's htL (t < Lq, derived in d4), so the one-line form clears htL
at block 18; the SITE is the one CS5 names. R2 is "hzero not passed to the count loop's lemma, so it stops inside that lemma at
its first step that needs p < z": the clear comes after block 8's own use, so the first remaining need is block 12's. R3 is "the
copy loop's conjunct t ≤ p + 1 not carried, so it stops at block 25's movechk probe of q".
