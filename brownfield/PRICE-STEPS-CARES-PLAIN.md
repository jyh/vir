# PRICE-STEPS-CARES-PLAIN — a step bound for the PLAIN translation of c-ares 1.11.0's count, and what hardening costs (STATUS-vir row 1021)

Written 2026-12-20 by the 308th vir head, BEFORE any line of a claims script or an instance for it. Nothing here is proved; it is a
price read off one printer run. The program is the term `cares_count_x86_value` is about, `lower2T Γk eTyK`: the same C function as
row 1018's (object-CARES/cares_count.c), translated by T with `--cap-var` and WITHOUT `--poison-join`. Row 1018's term is the
hardened one; the two differ only in that flag.

## What the printer shows (probes/steps2/CaresPlainPaths.lean, log bf-1284; census by cares_census.py, index word 2)

- CaresPlainPaths.lean is CaresPaths.lean with the import, the namespace and the printed term changed by a script (it is
  kept in the seat's kit of row 1021).
- The same 11 labels, the same calls between them, the same words on every edge (word 2 p's index, advanced by a checked add on
  4 -> 5 and 6 -> 1; words 3 and 4 name's capability; word 1 len), the same 14 tests (10 on a loaded cell, 4 index equalities), the
  same one loop class (labels 1 to 6), and the same 8 elementary cycles, every one advancing word 2.
- What differs is the hardened byte test: 18 paths (17 calls, 1 return), no let-block, no FAULT leaf, 12 loads (the hardened term:
  23 paths, 15 let-blocks, 5 FAULT leaves, 22 loads). Each of labels 1, 2, 3, 7 and 8 loads one byte and tests it, and each costs
  57 steps less here: 321, 356, 392, 457, 517 (hardened: 378, 413, 449, 514, 574). Labels 0, 4, 5, 6, 9 and 10 cost the same.
- **The price per advance, largest first: 1,840** for 1 -> 2 -> 3 -> 5 -> 6 -> 1 (hardened: 2,011), 1,712, 1,448 for
  1 -> 2 -> 5 -> 6 -> 1; an escape advances twice for at most 2,268, 1,134 per advance. The exit path after the loop costs
  321 + 457 + 517 + 393 + 291 = 1,979 (hardened: 2,150).

## What hardening costs, on this function
57 x86-model steps per byte that the loop tests (the let-block with `0 <= M <= 255` and its FAULT arm), so 171 per advance of p's
index on the worst cycle (three tested loads: `*p`, `*p` again for `\\`, `*(p + 1)`): 2,011 against 1,840, 9.3 % more. The figure
is a difference of two printed prices, per path, from two runs of the same printer; it is not yet a difference of two proved bounds.

## Which checker
No let-block and no FAULT leaf: StepsCheckL's rules suffice; StepsCheckK accepts the same (its letE rule is never met). The claim is
`a + 1,840 · d` with d = toNat (Ln - index), so `a + 1,840 · Ln` at the start, a near 38 + 95 + 1,979 = 2,112 (the claims script
derives it).

## The price
1. The claims model: cares_claims.py's run on bf-1284 needs one change, named before it is made: its C model faults on a cell outside
   0..255 (the hardened byte test), which the plain term does not test (it reads the byte's low 8 bits). Everything else (no
   let-blocks, no FAULT leaves) is a case the model already handles.
2. The generator: mk_kj_steps.py with Kv's names (Γk, eTyK, kvTr; `kv_compile_noovf`, `kv_value_typed`, `kv_noFaultPV`,
   `kv_typed_halts`, `kv_roomy`), the premises of `cares_count_x86_value_reaches` (TotalKv.lean) as text.
3. Builds: 3 (instance, controls, closed call: ClosedKv.lean's call), as row 1020.
4. RESULTS-STEPS-CARES-PLAIN beside RESULTS-STEPS-CARES, with the two bounds' difference.

## Wrong if
A label's price, or a cycle, differs from these when the claims model walks the same log; or a path of the plain term reads a cell
the hardened one does not.
