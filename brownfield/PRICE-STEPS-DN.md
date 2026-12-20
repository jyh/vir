# PRICE-STEPS-DN — what a step bound for the compiled dn_expand needs (STATUS-vir row 1010)

Written 2026-12-19 by the 305th vir head, BEFORE any line of a checker for it. Nothing here is proved; it is a price, read off
two printer runs, for the decision whether to build it. The program is musl's `__dn_expand` as brownfield compiles it
(`lower2T Γdn (eTyDn 0 0 0)`), the same term as row 1009's strlcpy is to its own.

## What the printer shows (probes/steps2/DnPaths.lean; logs bf-1237, bf-1238)

- The printer reads labels 0 to 79: 0 to 30 end in calls (or a FAULT), 31 to 79 each return (49 labels; 31 is reached from 5,
  10, 14, 19, 26, 30; the rest of that range is not reached). In all: 65 calls, 49 returns, 10 FAULT leaves, 0 calls with a frame
  on the stack (so no let-block calls out).
- ONE strongly connected class: labels 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 29 (by script over bf-1237's
  CALL lines). Inside it, two loops:
  - THE OUTER LOOP (C: `for (i=0; i < end-base; i+=2)`): label 6 sets word 5 (i) to 0; label 7 tests
    `sext.p32_64(w5) <s ofInt.w64(w7)`, w7 unchanged on every edge of the class; label 29 sets w5 to `chk.addNsw.w32(w5, 2)`.
    A pointer (label 15) sets the source index w9 from a loaded cell, so w9 is NOT monotone across outer trips.
  - THE COPY LOOP 21 -> 22 -> 21 (C: `while (j--) *dest++ = *p++;`): word 6 (j) by `chk.addNsw.w32(w6, -1)`, tested against 0;
    the source index w9 and the destination index w11 each go up by a checked add of 1.
- EVERY STORE is at index w11 into the capability (w14, w15), in labels 22 and 23 only, and w11 changes on exactly the edges
  22 -> 21 and 23 -> 27 (w11 + 1), each after a store at the old w11. Nothing sets w11 back. So d = toNat (w15 - w11) never goes
  up, and goes down by one at every copy.
- 14 LET-BLOCK positions in 7 labels (4, 8, 11, 16, 17, 22, 23; by script over bf-1238, distinct by price): a first part that
  branches and returns. 10 of them load a cell, test 0 <= M <= 255 and return, or load at index -1 (a fault, always: stepW
  needs 0 <= index); in label 23 two more test a 32-bit equality and return on both arms.

## Why StepsCheckL (row 1009) refuses it, by rule

| what | StepsCheckL | dn_expand needs | sites |
|---|---|---|---|
| A. let-blocks | `letE` only with `ret` first (chkL returns false otherwise); soundness over `.run c ρ []` | a frame stack: letE pushes (c2, env), a ret pops, a call only on an empty stack, a load at a negative constant index a FAULT leaf | 14 positions, 7 labels |
| B. the copy loop's measure | d = toNat (len - idx) refined at LOADS (D-LOAD) | the same d over (w11, w15), refined at a STORE (it faults outside [0, len) as a load does) | every store: labels 22, 23 |
| C. the outer loop's measure | x: a 64-bit word, a constant step, tests against constants | g = toNat (toInt w7 - toInt i), i a 32-bit word: G-ZERO (i := 0), G-MOP (`chk.addNsw.w32` of a constant: g less c, or the run ends), G-TEST (`sext.p32_64 i <s ofInt.w64 L`), G-CALL | labels 6, 7, 29 |

The claim would be `a + rg * g + rd * d` on StepsCheckL's box, g in x's place (no word of dn_expand counts down by a constant
across the whole run: j is reloaded at every label). C is the risky part: 32-bit and sign-extension forms, which StepsCheckL
does not have (StepsCheck2 has a 32-bit add in one window, a different form) and which my memory cards price high
(widths through `Width.n`, `toInt` of `sext`).

## The price

A twin, `Brownfield/StepsCheckK.lean`, copied from StepsCheckL by script (nothing proved is edited), then:
- A: `chkK` with an abstract frame stack; `chkK_sound` over `.run c ρ k` with the frames related by `Forall₂`; the ret and letE
  cases rewritten, the call case on an empty stack. About 80 to 150 lines changed. 2 to 4 builds.
- B: D-STORE beside D-LOAD (`ldRef` at a store). About 30 to 60 lines. 1 to 2 builds.
- C: g in x's place: the abstract values, `mopK` for addNsw.w32 / sext / ofInt, the test, the call; their soundness lemmas.
  About 150 to 300 lines. 4 to 8 builds.
- Then the instance: `dn_claims.py` (a copy of strlcpy_claims.py modelling the new arms; it derives the 32 labels' claims),
  `mk_` generators, controls pinned first. 3 to 5 builds.

Total: about 10 to 19 builds and 1,300 to 1,600 lines, most of them copied. Predictions (the claims, the bound, the controls)
pinned before the instance's first build, as for rows 996 and 1009.

## Not claimed

That the bound exists in this form: C is argued from the printer's names, not from the code's semantics; an op the printer
names may not mean what its name says at a width (`ofInt.w64` of a checked word, for one). That 14 positions are 14 code sites
(two paths can reach one site at one price; none is counted twice here, but the census is by price, not by site).
