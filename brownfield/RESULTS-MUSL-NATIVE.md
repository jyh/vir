# RESULTS-MUSL-NATIVE — STATUS-vir row 835: the native census of musl `__dn_expand`, v1.1.1 against v1.1.2

Scored 2026-12-06 by the 204th vir head on local branch `brownfield-layer` against PREDICTIONS-MUSL-NATIVE as pinned (549e2c00).
**6 of 6 HOLD**, with three disclosures and one FINDING (the fix's second change off the two bugs).

## Runs (object-MUSL/)
| file | what |
|---|---|
| dn-census-run1-crashed.out | run 1: T1–T9 as below, then a Python crash at T10 (my runner's parse: an empty dest prints `DEST `, and `.strip()` dropped the space the regex needed). **Disclosed post-pin fix:** one regex (`DEST ?`), marked in dn_census.py. No reading changed. The traceback's absolute path is redacted to `object-MUSL/` (3 lines). |
| dn-census-run2.out | run 2, the pinned case list complete: targeted 10, population 600. 18:01:46 to 18:02:13 by `date`. |
| dn-census-mutant-clamp256.out, dn-census-mutant-nobound.out | the two mutants on the pinned case list |
| dn-census.out | run 3: the pinned list plus **T11, added post-pin** (below) |
| dn-census-mutant-nobound-t11.out | the nobound mutant with T11 |

## Verdicts
| id | verdict | reading |
|---|---|---|
| N1 | HOLDS | T1: v1 `ASAN:heap-buffer-overflow WRITE DEST+4`; v2 `RET -1`; OVERFLOW |
| N2 | HOLDS | T2: v1 HANG (the 1 s timeout); v2 `RET -1`; HANG |
| N3 | HOLDS | T3 v1 `RET 257`, T4 v1 `RET 256`, v2 `RET -1` on both: CLAMP. T5 `RET 255` on both: AGREE |
| N4 | HOLDS | T6 to T10 AGREE with RET 3, 2, -1, -1, -1 |
| N5 | HOLDS as written | population 600 (run 2): AGREE 585 · HANG 12 · OVERFLOW 3; 0 UNEXPLAINED, 0 OTHER, rc 0. v2: 0 faults, 0 hangs. v1's 4 faults (T1 + 3) are all WRITE on DEST. **But see the FINDING: the population's BOUND 0 is a population limit.** |
| N6 | HOLDS | clamp256: T3 and T4 AGREE, T1 OVERFLOW and T2 HANG unchanged, population CLAMP 0, rc 0. nobound: T2 UNEXPLAINED, population HANG 0 (its 12 cases UNEXPLAINED) and BOUND 0, rc 1 |

## FINDING: the fix changes a second thing off the two bugs (BOUND)
- The population read BOUND 0. By hand, after run 2: in the message `C0 01 61 00` (src 0, space 10), the pointer at offset 0
  jumps to offset 1, inside itself; the label "a" is copied; the terminator is reached at the THIRD iteration. v1.1.2's counter
  runs `i = 0, 2` while `i < end-base = 4`, so the loop ends before that iteration and returns -1.
- Run 3, T11: v1 `RET 2`, v2 `RET -1`, the same dest bytes written by both (v2 writes "a" and its NUL, then refuses): **BOUND.**
  Under the nobound mutant T11 reads AGREE, so the class is the counter's.
- So off the overflow and the hang, the fix changes values in TWO ways: the clamp (254 for 256, CLAMP) and the iteration
  counter (a finite walk of more than ⌈(end − base)/2⌉ iterations is refused, BOUND). SURVEY-S2B-EIGHTH and
  PRICE-MUSL-DNEXPAND named only the clamp; both get an addendum.
- Why 600 random messages missed it: the shape needs four given bytes at length 4 and src 0, about one chance in a million per
  case with this palette. **A random population is not a search; a class predicted by reading the code needs a constructed case.**

## Limits
- Messages of at most 12 bytes in the population (and the 257-byte targeted ones); a 10-byte palette; 600 draws. The classes are
  exhaustive over these cases only.
- One platform (Apple clang 21, ASan -O0, this box).
