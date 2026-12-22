# PRICE-ONE-Z-CHECKER: can the checker that counts NULs replace the one that knows one zero cell? (row 1040)

Written 2026-12-21 by the 314th vir head. The layer has two checkers with a measure Z: StepsCheckZK (row 1024; one zero cell, at index + Z - 1) and StepsCheckZN (row 1034; at
least x of the next Z cells are NULs). The row's idea: one string is the case x = 1, so the second should accept the first's claims, and one checker would do.

## What the definitions say, before anything is run
In both, x is a WORD OF THE CALL, at the claim's position px, and carries the rate rx. In StepsCheckZN it is the number of strings as well (`ZN`: x ≤ the NULs among the Z cells). That is
right for sudo's loop, whose word 4 is the count of arguments left. It is not so for the one-string programs:
- strlcpy: x is dsize, then nleft, the room in the buffer. No word of the call holds "1 string".
- c-ares's count: x is word 5, and the main code passes 0. With x = 0, ZN promises no NUL at all, so Z-KNOWN gives Z ≥ nz + 0 and no byte can be learnt.

## Predictions, pinned before the probe (`attempts/OneStringProbe.lean`, one run, no line of either checker changed)
The claims are the committed tables of X86KA1jStepsZ and X86SvStepsZ, carried over field by field; nz is 0 everywhere, or one less than the box's low end of Z.
- **OZ1.** c-ares's table is refused at label 1 under both choices of nz.
- **OZ2.** strlcpy's start cannot be had: with x greater than Z, no memory and no f satisfy ZP (`zp_needs`, from `ZN.le`). A buffer of 4 and an empty string (Z = 1) is such a start, and
  the theorem of row 1012 covers it.
- **OZ3.** So, whatever labels of strlcpy's table are accepted, no theorem about strlcpy follows from it.

## The probe (bf-1364, bf-1365)
**Correction to the first paragraph, which was pinned:** the layer has three such checkers. strlcpy's claims are under the first, StepsCheckZ (row 1012); StepsCheckZK is that one with
let-blocks and an offset, and has the three c-ares counts. *(The non-author read, row 1044: "no byte can be learnt" is too strong. The rule asks for
c = nz and c + 1 ≤ the box's low end of Z, and not for x: a claim whose box has that end above nz learns a byte with x = 0 too.)*

bf-1364 is red at one place of my own proof of `oz2` (`decide` on a statement with free variables); its four lists are bf-1365's. bf-1365 is `saltbuild EXIT=0`.

| claims table | labels | refused under StepsCheckZN | accepted |
|---|---|---|---|
| c-ares's count (A1), nz 0 | 0 to 9 | 1, 3, 4, 6 | 0, 2, 5, 7, 8, 9 |
| the same, nz one less than Z's low end | 0 to 9 | 1, 3 | the other 8 |
| strlcpy at dsize 4, nz 0 | 0 to 15 | 12 | the other 15 |
| control: each table under its own checker | | none | all |

- **OZ1 HOLDS** (`oz1_a`, `oz1_b`, by the kernel).
- **OZ2 HOLDS** (`zp_needs`, `oz2`): for a buffer of 4 and an empty string the start's assumption is false of every memory.
- **OZ3 HOLDS**, and it matters: 15 of strlcpy's 16 labels are accepted, which reads like nearly done and is not. The claims speak of a start that the program has only for a buffer of at most one byte.
  Why label 12 is refused was not looked into.

## Verdict: no, not as it stands
The number of strings and the rate variable are one word in StepsCheckZN. One checker for both would need them apart: a claim names its count either as a word of the call or as a
constant, and `ZN`, Z-KNOWN and Z-CALL read the count, while the rate reads x. chkZ and chkLetZ would again not change. **Price: 8 to 14 builds** (row 1034 took 7 green ones in all, and
the four one-string programs would have to be carried over and compared), for no new theorem and no better bound. **Recommendation: do not.** The checkers stand, each with its instances. A reason to come
back would be a program with packed strings AND a separate size word whose rate is not 0.
