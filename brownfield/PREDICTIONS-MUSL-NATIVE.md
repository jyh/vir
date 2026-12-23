# PREDICTIONS-MUSL-NATIVE — STATUS-vir row 835: the native census of musl `__dn_expand`, v1.1.1 against v1.1.2 (pinned before the run)

Written 2026-12-06 by the 204th vir head on local branch `brownfield-layer`. **Pinned BEFORE the first run of
object-MUSL/dn_census.py.** A build-only check (compile and link, no case run) was made first.

## The objects
- object-MUSL/dn_native.c: the driver. The message and `dest` each sit in a heap block of EXACTLY their size, so ASan sees any
  byte past either; a 0-byte block is allocated as 1 byte and poisoned (a seat card: a 0-byte block has one readable byte here).
- object-MUSL/dn_census.py: builds both versions under ASan -O0 (`dn_expand.c` as `dn_v1`, `dn_expand_fixed.c` as `dn_v2`, both
  D1 only), runs 10 TARGETED cases and a POPULATION of 600 (seed 834) on each version with a 1 s timeout, and classifies each
  pair: AGREE · OVERFLOW · HANG · CLAMP · BOUND · UNEXPLAINED (its docstring defines each). `--mutant clamp256|nobound` builds
  `dn_v2` from a mutated copy of the fixed file.

## Predictions
| id | prediction |
|---|---|
| N1 | T1 (two labels, 8 bytes out, space 4): v1 `ASAN:heap-buffer-overflow WRITE DEST+4`; v2 `RET -1`; OVERFLOW. |
| N2 | T2 (a pointer to itself): v1 HANG; v2 `RET -1`; HANG. |
| N3 | T3 (256 bytes out) and T4 (255): v1 `RET 257` and `RET 256`, v2 `RET -1`, both CLAMP. T5 (254 bytes out): AGREE, `RET 255`. |
| N4 | T6 to T10 AGREE, with RET 3, 2, -1, -1, -1. |
| N5 | POPULATION: 0 UNEXPLAINED and 0 OTHER (rc 0); v2 never faults or hangs; no v1 fault is a READ or on MSG. The BOUND count is NOT predicted: it is what this census measures (whether the fix's iteration counter refuses a walk v1 finished). |
| N6 | `--mutant clamp256`: T3 and T4 read AGREE; T1 OVERFLOW and T2 HANG unchanged; the population's CLAMP count 0. `--mutant nobound`: T2 reads UNEXPLAINED (rc 1); the population's HANG and BOUND counts are 0. |

## What would show it wrong
- N1–N4 failing on a hand-built case: the reading of :8–21 in SURVEY-S2B-EIGHTH is wrong.
- N5 UNEXPLAINED > 0: the fix changes behaviour off the two bugs in a way the survey and price did not name.
- N6 not as stated: the classes cannot see the change they name (a census that cannot fail).
