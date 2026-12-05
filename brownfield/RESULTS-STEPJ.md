# RESULTS — STATUS-vir row 736: the steppers learn T's `--poison-join` statement (PREDICTIONS-STEPJ, pinned 8053ef2)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the pin (8053ef2); StepJ.lean, the control and its
red generated and committed before any build; bf-490 (red, a namespace); bf-491 (green); ADDENDUM 1 with the red's derived
site; bf-492.

**The poison statement is now a stepper move, not a hand step.** `vrunVJ` (value proofs) and `vrunRSNJ` (in-range proofs) step
T's `--poison-join` statement wherever it occurs: the value side closes the test from byte facts in CONTEXT (a stepper cannot
invent the address a read happens at), the in-range side needs no fact at all. The control re-proves row 734's two hand-stepped
proofs (GreenCaresSizeCvJ's `z1`, SrcZj's `z1B`) through the extended steppers with no step written for the statement.

| id | measured | verdict |
|---|---|---|
| SJ1 | bf-490: `saltbuild EXIT=1`, ONE error (`srcR_iteB` is `Brownfield.SRS`'s, unqualified); bf-491 GREEN: `letIteT_rule` and `srcR_pj` on [propext, Classical.choice, Quot.sound]. | **FALSIFIED as worded ("at its first build")**; green at the second |
| SJ2 | bf-491: `saltbuild EXIT=0`, 0 errors, 0 `sorry`; `z1_ctl` and `z1B_ctl` on the three axioms. | **HOLDS** |
| SJ3 | bf-492 (the byte facts removed from `z1_ctl`): `saltbuild EXIT=1`, **ONE error at :36:25**, in `z1_ctl` only (`vrunVJ` stopped at the statement; `ite_cases` met it). | **HOLDS** |
| SJ4 | 3 logs (bf-490..492) against the bound 4. `git diff --name-only --diff-filter=MDR 8053ef2^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**3 of 4 HOLD; SJ1 false as worded.**

## For row 735 (the hardened count, 7 statements)
The price's step 1 is done: with `vrunVJ`/`vrunRSNJ` the count's value and in-range proofs need no per-statement hand step.
What remains per read is the value side's byte facts at that read's address (PRICE-HARDENED-COUNT's named risk): the count's
proof must bring `hbyte` at each address into context before the stepper reaches the read.
