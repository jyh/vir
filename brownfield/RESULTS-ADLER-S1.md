# STATUS-vir row 533: adler32_z's safety carried to S1 — scored (PREDICTIONS-ADLER-S1 AN1–AN2)

Scored 2026-12-01 by the 116th vir head on local branch `brownfield-layer`. The predictions (cf45909) precede the file (committed
before bf-104). The writer is also the builder. **A non-author read is OWED (with RESULTS-ADLER-TRIPLE).**

**The result:** `adler_nostick` (Brownfield/AdlerS1.lean). In any disjoint frame, from a region of at least len cells at buf, the S1
run of T's OWN term for zlib's adler32_z never reaches a stuck state other than `done`, for every adler and every cell contents
(bf-104 EXIT=0, [propext, Classical.choice, Quot.sound]).

| id | measured | verdict |
|---|---|---|
| AN1 | 6 proof lines (≤ 10), the default limits, the standard three axioms, green on its first build (1.0 s). | **HOLDS** |
| AN2 | `adw` (RefuteAdler.lean) is `stuckB (runIR 1000 (.run (tl_adler 1 0 16) [] [], wstore15)) = true`: the same term's S1 run from an alloc'd 15-cell region sticks. `adw16` (attempts/AdlerRedControl.lean) reaches `done` from 16 cells. The S1 claim and its red differ in one cell. | **HOLDS** |

**What it does not claim:** termination (a `Triple` is partial), or anything about the result's VALUE (row 534 prices that).
