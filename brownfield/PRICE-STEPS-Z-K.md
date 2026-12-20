# PRICE-STEPS-Z-K — what a bound in z, not Ln, needs for the hardened c-ares count (STATUS-vir row 1023)

Written 2026-12-20 by the 308th vir head. A price page only: no checker, claims or instance line is written. The bounds of rows
1020 to 1022 are in Ln, name's capability length. Every count's reaches theorem also names z, the index of name's first zero byte
(z < Ln), and the loop reads only cells 0 to z (the escape's `*(p + 1)` is read only where `*p` is a backslash, so at most cell z;
the tail reads `*name` and `*(p - 1)`). A bound in z is what the function costs; one in Ln is what the buffer could cost. Row 1012 gave strlcpy such a bound with
StepsCheckZ (a measure that reads memory); this page says what the same needs here, by rule, against the two checkers' texts.

## What StepsCheckZ lacks for this term (Brownfield/StepsCheckZ.lean, by line)
1. **Let-blocks and FAULT leaves.** chkZ checks a `letE` only when its first part is a `ret` (StepsCheckZ.lean:271-275; any other
   first part is `false`) and has no negative-index load arm: the hardened byte test (`0 <= M <= 255`, else a load at -1) is
   refused at every load of name. StepsCheckK's `chkLet` and `negIdx` (StepsCheckK.lean:20-22, 30-57) are what accept it. The plain term
   (row 1021) has no let-block: this item is the hardening's only.
2. **Z-LOAD at an offset.** `ldZ` (StepsCheckZ.lean:169-172) gives a cell whose low byte is 0 if Z ≤ 1 only for a load AT the index
   (`c = 0`). The escape's `*(p + 1) != 0` is a load at offset 1; after it the loop advances twice (4 -> 5 and 6 -> 1), and Z-CALL's
   mode (i) (`c + 1 ≤ max 1 (z low end)`) needs Z ≥ 3 for the second advance, which only an offset-1 Z-TEST can give (Z ≥ c + 2 where
   the cell at index + c is not 0, given the cells before it are not 0). `AVZ.cz` would take the offset; `ldZ`, `refineZ` and their
   soundness lemmas change with it.
3. **A claim with no dst capability.** ZP (StepsCheckZ.lean:48-50) requires that no cell of the claim's dst capability holds the
   zero's address, and `startZ` reads the dst base and length from the main code's ARGUMENTS (`mainZ n₀ lb lj ldb ldl`): the count's
   driver passes name and Ln only. A flag (no dst: ZP's last clause dropped, and Z-STORE refusing every store) or a length-0 dst word
   pair; the flag is the honest form, and it touches ZP, `entryZ`, `startZ` and the proofs that read them.

## The route, by the G precedent
G (StepsCheckG.lean, row 1010) was made the same way: a script (probes/steps2/mk_g0.py, 61 lines) merged K's let-block rules into a
standalone copy of L under new names, built as a baseline before any rule changed; then the rule changes, each red first.
1. `mk_zk0.py`: StepsCheckZ's text with K's `negIdx`, `chkLet` and the letE arm and their proofs (item 1), under new names
   (StepsCheckZK.lean). A baseline build, and strlcpy's Z instance re-run against it (it has no let-block: it must still pass).
2. Items 2 and 3 in that copy, each with a red-first control.
3. A claims model (cares_claims.py's walk with Z's rules: strlcpy_z_claims.py has them) and predictions, then the instance as
   rows 1020 to 1022 did.
Estimate: 2 executors (the merge, the two rules), 10 to 20 builds, by G's (13 for its checker arms, 18 in all) and Z's (row 1012).
The first risk is item 2's soundness proof (a cell at index + c, and the cells before it, under ZP); the second is the measure at
the tail, which reads `*(p - 1)` after the loop (a load at offset -1: Z-LOAD gives nothing there, and none is needed).

## Wrong if
A path of bf-1280 that this page says chkZ refuses is accepted by it (a model run of strlcpy_z_claims.py's walk over bf-1280 would
show it, and is the first act of the row if it is taken), or a loop advance that needs no offset-1 test.

## Addendum 1 (2026-12-20, the 310th head, STATUS-vir row 1024's first act): the model run. Neither "wrong if" happened
`probes/steps2/cares_z_walk.py logs/bf-1280.log` (output cares_z_walk.out, re-run byte-equal; a MODEL, no Lean) copies strlcpy_z_claims.py's
walk with one switch per item above, and gives c-ares a Z design: x is word 5 (as cares_claims.py), the index word 2, name words 3
and 4, no dst. ZP is assumed on the loop's labels [1..6] and at label 0, and never on the tail [7..10]; both sets come from the call graph.
The z boxes' low ends come from the calls' index offsets: 2 at labels 2, 3, 5 and 6, and 3 at label 4. rz is the least rate with a fixpoint.
- With all three switches on, the table is accepted at **rz = 2,011** (rz - 1 has no fixpoint), the K model's rd. The bound in z is
  38 + 1,628 + 2,011 (z + 1) = **3,677 + 2,011 z** word steps. Since z <= Ln - 1, this is at most 1,666 + 2,011 Ln: 617 below row 1020's 2,283 + 2,011 Ln.
- **Item 1** off (chkZ's letE arm): every path of labels 1, 2, 3, 7 and 8 is refused (10 call paths through a let-block, 5 FAULT
  leaves), and nothing else is.
- **Item 2** off (Z-LOAD at the index only): exactly ONE path is refused, 3 -> 4 (label 4 needs z >= 3, label 3 has 2). This is the double
  advance. The other advances (4 -> 5 and 6 -> 1, each +1) pass on the z >= 2 that label 1's offset-0 test gives. The sound form of the
  rule is "where Z >= c + 1 is known, a cell at offset c that is not 0 gives Z >= c + 2". Z need not be the FIRST zero, so the rule
  needs no fact about the cells before that one.
- **Item 3** off (dst words required): every Z-CALL (i) in the loop is refused (11 paths, labels 0 to 6), and MAIN passes one capability.
- All three off (StepsCheckZ as written): labels 0 to 8 are refused. Item 1 masks item 2 at label 3 there, so each item was seen alone first.
- The bound in z was tested against cares_claims.py's own runner and C5 inputs (imported, not copied): 76 runs have a cell of low byte 0, and
  the runner and the C model agree on 76 of 76. **0 runs are over the bound**; the least slack is 1,394 and the largest exact / bound is 0.7699.
  ⚠️ These runs are BLIND to a bound one step too low: a rate of 2,010 or a constant of 3,676 is also never exceeded. The rate's
  control is the fixpoint (rz - 1 has none); no run here tests the constant.
Next on this route: step 1, `mk_zk0.py` and the baseline build.

## Addendum 2 (2026-12-20, the 310th head): route step 1 done. StepsCheckZK, the baseline, is green at its FIRST build
- `probes/steps2/mk_zk0.py` writes Brownfield/StepsCheckZK.lean (1,602 lines, sha256/16 06fe9c4c2ee045e5) from StepsCheckZ.lean and
  StepsCheck2K.lean. Every marker and every replacement is counted, and all held at the first run. Every name of StepsCheckZ is
  kept, in namespace Brownfield.NSZK. `chkLetZ` is made from chkZ's OWN arms: inside a let-block, Z-LOAD, Z-STORE, Z-TEST and
  Z-KNOWN act as outside it. A return hands its words, box and price to the continuation, a load at a negative constant is a FAULT
  leaf, and a call is refused. chkLetZ_sound is likewise made from chkZ_sound's own arms. chkZ's letE arm, and that arm of
  chkZ_cost and chkZ_sound, are StepsCheck2K's. **bf-1312: EXIT=0 at the first build, 0 errors both ways.** `chkZ_sound`,
  `cheap_labelZ`, `cheap_mainZ` and `chkLetZ_sound` (NSZK) are on propext, Classical.choice and Quot.sound.
- The control, strlcpy re-run (`mk_zk_base.py` → probes/steps2/ZKBaseline.lean). It takes every GREEN Z result of row 1012 (the
  claims, the start, the controls ZX0, ZX1, ZX4 to ZX8, ZX2b, ZX3b, ZX3b', and ZX2/ZX3 as measured), and reads them with NSZK in
  place of NSZ. **bf-1315: EXIT=0, 0 errors**, 16 theorems: all of strlcpy's results are the same on the baseline.
- A first cut of the control (bf-1313, EXIT=1) copied X86SvStepsZCtl.lean whole, including its ZX2 and ZX3 at their PINNED
  lists, and those two went red. That file keeps row 1012's missed predictions as a record; it was red at bf-1264 too, and its
  green successors are Ctl1 and Ctl2. That was the wrong subject, not a difference between the checkers. bf-1314 was a probe that
  printed both checkers' lists. It went red at its own import of that same file (EXIT=1), was taken out of the tree, and its log
  is kept.
Next: items 2 and 3 in this copy, each red first on a synthetic term that isolates it. Item 2 is a double advance with dst words
present; item 3 is a call in a program with no dst capability.

## Addendum 3 (2026-12-20, the 310th head): item 2 done, red first
- **The control first** (probes/steps2/ZKItem2.lean, cd9245d5). It is a synthetic label shaped like c-ares's label 3, with dst
  words. A: offset 0, z 1 -> 2, accepted. B: offset 1, z 2 -> 3, accepted. C: offset 1, z 2 -> 4, refused. D: offset 1, z 1 -> 3,
  refused. On the baseline it was red at B alone, 1 error (bf-1316).
- **The rule** (probes/steps2/mk_zk1.py, counted replacements in StepsCheckZK.lean, 36 lines in, 32 out). `cz`, `zw` and `zt n`
  carry the load's offset c and mean "if Z <= c + 1". Z-LOAD gives `cz c` at the index plus c >= 0 where c = 0 or the box already
  has Z >= c + 1. Z-TEST gives Z >= c + 2. At c = 0 every arm is the old one. The proofs changed only there: notZ_sound, mopZ_sound's
  three Z-TEST bullets, and refineZ_sound's zt arm. In ldZ_sound, Z = c + 1 follows from either side of the new condition.
  **bf-1317: EXIT=0 at the first build**, the four theorems on the three axioms.
- The control is then green: A, B, C and D as stated (bf-1318). strlcpy's 16 results are unchanged (bf-1319).
- The model put the condition Z >= c + 1 at the test; the checker puts it at the load. Tests only raise z's low end, so on c-ares
  the two agree.

## Addendum 4 (2026-12-20, the 310th head): item 3 done, red first. Route step 2 is complete
- **The control first** (probes/steps2/ZKItem3.lean, 9133d879). Its program's words hold no dst capability, and a claim says "no
  dst" by naming dst positions past the words. G: a mode-(i) call between two such claims, accepted. H: the callee's z >= 3,
  refused. E: the callee names a dst word the caller lacks, refused. Red at G alone (bf-1320).
- **The rule** (probes/steps2/mk_zk2.py, counted, in place). Z-CALL (i) needs the callee's dst words to be the caller's UNLESS the
  callee's dst length position is past the call's words. Then the callee's dst length is 0, and ZP's dst clause holds of no cell
  (new: `ZP_of_nodst`). Every store is refused, since no word is marked `dbase`. The start needs nothing new: at positions past
  main's words `mainZ` marks no dst word, so the top theorem's ZP has dst length 0. This is the page's "length-0 dst pair", and it
  comes from the claim's own words; no flag was needed. [REFUTED for startZ, 12-20 by the 311th head: startZ also asks for dbase
  and dlen at the claim's dst positions in the CALL's words, so it refused c-ares's start. PREDICTIONS-STEPS-CARES-Z addendum 1;
  fixed by probes/steps2/mk_zk3.py at 028b546c.] **bf-1321: EXIT=0 at the first build**, the four theorems on the three
  axioms.
- Item 3's control is then green: G, H, E as stated (bf-1322). Item 2's is green (bf-1323), and strlcpy's 16 results are
  unchanged (bf-1324).
Next: route step 3, the claims model and predictions for c-ares in z, then the instance. The design is cares_z_walk.py's, with
dst positions past the six words.
