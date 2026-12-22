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
