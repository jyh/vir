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
