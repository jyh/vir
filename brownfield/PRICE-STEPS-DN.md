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

## ADDENDUM 1 (2026-12-19, the same head, after arms A and B and before any line of C)

Done since the price: A, `Brownfield/StepsCheckK.lean` (bf-1239, green at the first build; probe bf-1240); B, D-STORE in the same
file (bf-1241, green at the first build). 3 builds, against A's 2 to 4 and B's 1 to 2. C's risky part first:
`probes/steps2/GProbe.lean`, the four word facts C needs, against `decWL`, `MOp.apply` and `encW` (bf-1242 red at the first, the
width pitfall; bf-1243 green): G1 a checked 32-bit add that does not fault adds exactly at 32 bits; G2 `sext.p32_64` keeps the
number; G3 `ofInt.w64` of an int word gives the word back; G4 `cmp.slt.w64` is the order of `toInt`.

C's design, fixed here before its first line (a twin `StepsCheckG.lean` of StepsCheckL with x replaced by g, A and B carried):
- The tracked words: I (the counter, a 32-bit value in a word), L (its bound), and d's i and l as StepsCheckL's.
  g = toNat (L.toInt - I32 I), I32 w = (w.setWidth 32).toInt. The box is over (g, d).
- Abstract values: StepsCheckL's minus `lin`, plus `gi c` (I32 w = I32 I + c), `gs c` (w.toInt = I32 I + c), `gl` (w = L);
  `rng` reads g in place of x.
- G-MOP: `chk.addNsw.w32 [gi c, con k]` is `gi (c + I32 k)` (G1); `sext.p32_64 [gi c]` is `gs c` (G2); `ofInt.w64 [gl]` is `gl`
  (G3); `cmp.slt.w64 [gs c, gl]` with 0 <= c is `rng false (c + 1) (2^64)` (G4: I32 I + c < L iff g >= c + 1).
- G-CALL: a callee's I word `gi c` (0 <= c) with its L word `gl` gives g' = g - c; a callee's I word `con 0` from a caller whose
  claim reads I as 0 (G-ZERO, the flag `gz`, as D-ZERO's `zi`) gives g' = g.
- dn_expand's claims, from the printer: labels 0 to 6 with gz (L at word 17 at label 0, word 7 after it; label 6 sets I := 0 and
  calls 7); labels 7 to 29 with I = word 5, L = word 7; d over (w11, w15), with zi at label 0 (it sets w11 := 0).
- Price for C unchanged: 4 to 8 builds from bf-1244. If its first build of the twin's x-to-g rewrite is not green by the third,
  re-price before the fourth.

## ADDENDUM 2 (2026-12-19, the same head, before any line of C's step 2; StepsCheckG step 1 green at bf-1245)

C's design refined from ADDENDUM 1, read against StepsCheckL's own D arms: g is a second d. Its index word I is read at 32 bits
(`gi c`, as `idx c`), its length word L is `gl` (as `len`), `goff`/`gOk`/`gcut` mirror `ioff`/`dOk`/`dcut`; G-TEST (the slt test)
refines the box where D-LOAD's load does; G-MOP (the checked 32-bit add) moves the index where D-IDX's checked add does.
NO `gz` flag: `zi` now means that BOTH indexes are 0 at entry (hz : zi = true → p.i = 0 ∧ p.I = 0), and a `zi` claim's entry
reads both index words as `con 0`. A `zi` caller reads a constant at either index place as an offset (D-ZERO and G-ZERO), so label
6's `i := 0` passes `con 0` to label 7 at offset 0. NEW: a `zi` label may be CALLED, by a `zi` caller that passes `con 0` at both
index places (StepsCheckL refuses every `zi` callee). dn_expand: labels 0 to 6 are `zi` (w5 = 0 and w11 = 0 there: label 0 sets
both, MAIN passes 0, and labels 1 to 6 keep them); labels 7 to 29 are not.

## ADDENDUM 3 (2026-12-19, the same head, after C step 2 and before any line of a fix): TWO FINDINGS, C's design was wrong

StepsCheckG built to ADDENDUM 2 (bf-1247, with arithG's gl rule bf-1251) CANNOT accept dn_expand, under any claim table. Found by
an executor's model of chkG over bf-1238 (probes/steps2/dn_claims.py, dn_claims.out; no Lean run), verified by the seat against
the code:
1. LABEL 29 FAILS gOk. The outer step is `chk.addNsw.w32 w5 2` (gi 2), and gOk, mirrored from dOk, asks c <= the caller's low
   end of g. For d that holds because a load at the index proves d >= c + 1 before the index moves; for g the only refinement is
   label 7's test, which proves g >= 1, and every call from 8 to 29 passes I unchanged. So 29's low end is at most 1 and the step
   asks 2. The error is ADDENDUM 2's ("g is a second d"): g's steps can overshoot the test that guards them.
2. THE START FAILS startG. It asks `gl` at the first label's bound place (word 17); MAIN passes a program constant there (`en`;
   0 in the printed instance). StepsCheckL's startL took a constant for x; startG lost that arm.
A truncating G-CALL (g' = g minus c, cut at 0) is sound but forces a full outer trip per unit of g (one linear claim must pay the
trip at g = 1 that lowers g by 1): 54,305 per unit of en, twice the loop's cost per unit. REJECTED for the next fix.

THE FIX, fixed here: (F1) the measure is h = toNat (ceil ((L.toInt - I32 I) / k)), k a field of ParG (k = 1 gives g back; dn
uses k = 2). As integers ceil ((x - c) / k) = ceil (x / k) - c / k when k divides c, so a step of c lowers h by exactly c / k;
the test I + c' < L gives h >= ceil ((c' + 1) / k) (h >= 1 at c' = 0); G-CALL asks k | c and c / k <= the caller's low end of h
(label 29: 1 <= 1). The rate is one outer trip per unit of h, half a trip per unit of L. (F2) startG accepts `con w` at the
first label's bound place and reads L as w, the bound stated at that constant.
Price: F1 3 to 6 builds, F2 2 to 3; then dn_claims.py's model follows (G-CALL in units of k) and the instance is pinned. The
executor's per-label table (labels 0 to 28, 30, 31 pass; rd = 15,205; three controls each move the verdict) is the part a later
pin reuses.
