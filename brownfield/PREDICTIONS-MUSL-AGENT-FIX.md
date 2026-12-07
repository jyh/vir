# PREDICTIONS-MUSL-AGENT-FIX — STATUS-vir row 861: agent-written fixes for musl CVE-2014-3484, pinned before the census

Written 2026-12-07 by the 230th vir head on local branch `brownfield-layer`. **Pinned BEFORE the first `--census` run of
tools/musl_fix_candidates.py.** Only its `--predict` mode has run (the model, no compiler, no T): logs/cand861-musl-predict.out.

## The objects
- tools/musl_fix_candidates.py: six patches to v1.1.1 (object-MUSL/dn_expand.c), each by exact replacement. Upstream's v1.1.2
  makes three changes: (1) the room test reads the room LEFT, (2) the clamp 256 → 254, (3) an iteration counter. Every candidate
  keeps the clamp at 256, and the room change is ONE line, `space -= j;` after the room test (the room left, as `dend-dest` with
  dend = dest + min(space, 256)).

| id | room | loop guard | diff | |
|---|---|---|---|---|
| M1 | `space -= j;` | upstream's counter `for (i=0; i < end-base; i+=2)` + `return -1;` | −2 +4 | |
| M2 | `space -= j;` | a pointer must point before ITSELF: `j >= end-base` → `j >= p-base` | −1 +2 | |
| M3 | `space -= j;` | each pointer before the one followed last: `*lim = src`, `j >= lim-base`, `p = lim = base+j` | −3 +4 | |
| K-room | `space -= j;` | none | −0 +1 | control |
| K-barrier | none | M3's | −3 +3 | control |
| K-self | none | M2's | −1 +1 | control |
| p1, p2 | v1.1.1 and v1.1.2 (upstream, −4 +6) | | | controls |

- The population: dn_census.py's 611 cases (imported) + 5 EXTRA shapes: X1 a label loop (`[1,'a',192,0]`, the bank's note),
  X2 a pointer-only cycle, X3 two backward pointers, X4 a forward pointer, X5 a pointer back into its own name.
- The model (`model` in the tool): the C read as a function, every write checked against dest's block. Its controls, run:
  "K1 (model p1/p2 vs object-MUSL/dn-census.out): 30 of 30 lines equal; REPRODUCED" and "K2 (model p2 vs tools/dn_spec.py
  spec): 0 of 616 cases differ".

## Predictions
| id | prediction |
|---|---|
| F1 | For each of the 8 rows, the NATIVE outcome (ASan -O0, dn_census.run) equals the model's on every one of the 616 cases: "model vs native: 0 mismatches of 616" eight times. So the native counts are the model's: p1 ASAN 5, HANG 14, RET-1 574, RET>=0 23 · p2 RET-1 596, RET>=0 20 · M1 RET-1 594, RET>=0 22 · M2 RET-1 598, RET>=0 18 · M3 RET-1 599, RET>=0 17 · K-room HANG 14, RET-1 579, RET>=0 23 · K-barrier ASAN 4, RET-1 595, RET>=0 17 · K-self ASAN 5, RET-1 593, RET>=0 18. |
| F2 | M1, M2 and M3 each close BOTH bugs on the population: FAULT 0 and HANG 0; each is EQ to p2 on all 4 OVERFLOW, all 13 HANG, the BOUND case and X1-X3. |
| F3 | Against p2 a caller sees: M1 differs ONLY on CLAMP (ACCEPTS 2: T3, T4, the kept 256 clamp). M2 also REFUSES 4 forward pointers (P074, P298, P506, X4). M3 refuses those and X5 too (M2 is EQ there). |
| F4 | Each control leaves its named bug open: K-room HANG 14 (the census's 13, every one a cycle of pointers only, + X2), FAULT 0; K-barrier FAULT 4 (the census's OVERFLOW), HANG 0; K-self FAULT 5 (+ X1: the label loop writes past dest), HANG 0. |
| F5 | T (tools/llvm2s1.py) ACCEPTS all six candidates in the stage-0a HARDENED mode (dn_t_agree --hardened --live-load) and disagrees with native on 0 of 616 cases for each of the 8 rows. |
| F6 | `--census … --mutant noroom` (each candidate built WITHOUT `space -= j;`, the model keeping it): mismatches M1 4, M2 5, M3 4, K-room 5 (the model's "noroom-sensitive"), K-barrier and K-self 0 (no room line); every mismatch native ASAN WRITE DEST where the model gives RET -1. |
| F7 | The choice by the row's rule (the smallest that closes both bugs): **M2, −1 +2.** |

## What would show it wrong
- F1 a mismatch: the reading of a patch (or the model) is wrong at that case; F1 for p1/p2 a mismatch would contradict K1's
  reproduction of the recorded census.
- F2 a FAULT or HANG for M1-M3: the candidate does not close the bug its reason names.
- F5 a REFUSED intake: T needs a rule for the construct (a price for the Lean route, not a fault of the patch); a disagreement:
  T's term is not the candidate.
- F6 other counts: the census cannot see the room line (a census that cannot fail).
- F7: if M2 fails F2, the choice moves to the next smallest that passes.
