# PRICE-STEPS-STRLCPY-L — strlcpy's step bound in L, the index of the first zero (STATUS-vir row 1012)

Written 2026-12-19 by the 305th vir head, before any line of it. A price, read off the printer's log bf-1229 by script
(the sites below), for the decision whether to build it. Row 1009 proved the bound in Ls, the source capability's length
(`strlcpy_x86_steps`); a bound in L, where the string's first zero is, was argued there and not proved (its read's F8).

## The sites (bf-1229, probes/steps2/StrlcpyPaths.lean v2)
- Loads of the source capability (w9, w10) at index w5, offset 0: label 3 (loop A) and label 12 (loop B). Each loaded value is
  tested against 0: at 32 bits in label 3 (`(*dst++ = *src++) == '\0'`), at 8 bits in label 12 (`while (*src++)`).
- Stores to the destination capability (w7, w8) at index w6: labels 3 and 10. No store to the source capability.
- w5 goes up by one per trip of either loop (labels 3 and 12, a checked add); MAIN and label 0 set it to 0, and no other label
  changes it (word 5 of every call in bf-1229, by script).

## What a checker needs (none of it is in StepsCheckL, K or G)
1. A measure that reads MEMORY: z = the distance from the index to the first cell of the source that reads 0 (or to the
   length, where none does), so z <= d. Every abstract value so far is about words; z is about cells.
2. A load-and-test arm: a load at offset 0 of the claim's source capability yields `cell`, and a test of `cell` against 0
   refines z (false: z >= 1; true: z = 0). The two widths (32 and 8 bits) agree only for cells that hold bytes: a premise.
3. A frame: z at a label's entry stays z along the path only if no store reaches a source cell. Both stores go to the
   destination capability, so a premise that the two capabilities' cells are disjoint (strlcpy_x86_reaches's separating
   conjunction gives it at the x86 level; the word-level claim needs its own) and a store arm that checks the capability.
4. Soundness over memory: chkL_sound's induction ignores the memory; this one carries "the source cells equal the entry's" through
   every step, a new invariant in every case.

## The price
A twin of StepsCheckL with d replaced by z (or G's two-measure box with z beside d), memory in the invariant: about 1,300 to
1,600 lines, most copied, and 8 to 15 builds; the risky part is 4 (every case of the soundness proof gains the frame). Then
the instance (claims by a copy of strlcpy_claims.py) and a new top theorem whose premises add "the source cells hold bytes"
and "the two capabilities are disjoint", compared with strlcpy_x86_reaches's own by premises_same.py.

## The decision
Queued after row 1010's arm C (dn_expand), which builds the two-measure box this would reuse. Not started.
