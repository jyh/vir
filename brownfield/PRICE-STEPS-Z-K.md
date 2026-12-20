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
