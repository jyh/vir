# PRICE-STEPS-CARES-A1 — a step bound for agent A1's text of c-ares 1.11.0's count (STATUS-vir row 1022)

Written 2026-12-20 by the 308th vir head, BEFORE any line of a claims script or an instance for it. A price read off one printer
run. The program is the term `cares_count_a1_x86j_value` is about, `lower2T Γka1j eTyKA1j`: object-CARES/cares_count_a1.c, agent
A1's text of the count, hardened (`--poison-join`). It differs from row 1018's C in one line: the tail adds 1 whenever the name is
not empty (`if (*name)`), where c-ares 1.11.0 also asked `*(p - 1) != '.'`, the test behind CVE-2016-5180's under-count.

## What the printer shows (probes/steps2/CaresA1Paths.lean, log bf-1288; census cares_census.py, index word 2: cares_a1_census.out)
- CaresA1Paths.lean is CaresPaths.lean with the import, the namespace and the term changed by a script (it is
  kept in the seat's kit of row 1022).
- The loop is the hardened count's, label for label: labels 1 to 6 at the same prices, the same 8 cycles, every one advancing word 2,
  the worst 2,011 per advance (1 -> 2 -> 3 -> 5 -> 6 -> 1).
- The tail is shorter: 10 labels, not 11 (no load of `*(p - 1)`): 20 paths (15 calls, 1 return, 4 FAULT leaves), 12 let-blocks,
  18 loads, 8 byte tests. After the loop: 378 (label 1 to 7) + 500 + 368 + 266 = 1,512 (hardened: 2,150).

## Which checker
StepsCheckK, no new rule, as rows 1020 and 1021: rd = 2,011, d = toNat (Ln - index); a is near 1,607 at label 0 (95 + 1,512), the
start 38 + 1,607 = 1,645 (the claims script derives both).

## The price
The claims model: cares_claims.py with the term file and its def names, this page, and the C model's tail (`if (*name) len++`),
each a named change made by a script; the generator: mk_kj_steps.py with KA1j's names (`kA1j_roomy` is spelt with a capital A);
3 builds. RESULTS-STEPS-CARES-A1 beside rows 1020 and 1021.

## Wrong if
The claims model walks a path, price or cycle of bf-1288 differently from this page.
