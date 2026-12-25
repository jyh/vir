# PREDICTIONS — STATUS-vir row 778: the bottom edge as a TEST ORACLE, the c-ares arm

Pinned 2026-12-05 by the 183rd vir head on local branch `brownfield-layer`, BEFORE tools/cares_oracle_x86.py has run a build. No
Lean. PRICE-ORACLE-X86's arm O1 for c-ares (8 of the 23 hardened x86 headline theorems): clang's x86-64 code for each version,
under Rosetta, against the values our x86 theorems PROVE our compiled code returns. Row 777 did crc32 (RESULTS-ORACLE-CRC32, 6/6).

## What is compared, and to what
| version (size source + object-CARES/cares_encode.c) | proved room (the count's x86 theorem) | proved writer value (the version theorems) | domain |
|---|---|---|---|
| p1, 1.11.0 (cares_count.c) | `cntK`: `cntS` of tools/cares_count_check.py (row 709: "0 disagreements" with cares_native.count_p1) | `retC (enc s)`: `enc` of tools/cares_enc_check.py | the writer: off the bug (not `ends_esc`) |
| p2, 1.12.0 (cares_size_fixed.c) | z + 2 | `retC (enc s)` | every name |
| A1, the agent fix (cares_count_a1.c) | `cntA1` = `1 + lc (bsR name fn z 0) + (if 0 < z then 1 else 0)` (GreenCaresRelA1.lean), transcribed in the tool | `retC (enc s)` | every name |

## Measured before the pin (not predictions; the population only, no build: a scratch script loading the pinned tool)
- cares_native's population: 5,471 names (the arm64 run, logs/t709-witness.out: "population: 5471 names; names with endsEsc: 191");
  `ends_esc` 191, so p1's writer domain is 5,280; `enc` fails (-1) on 1,957; `cntA1` and `cntS` differ on 1,369 names, exactly
  the 1,369 nonempty names ending in '.'.
- The arm64 MODEL (cares_native.run_model, scored against native in row 708) meets every proved value: p1 room 5471 of 5471,
  writer 5280 of 5280; p2 room 5471 of 5471, writer 5471 of 5471; p1 off the domain a WRITE one byte past the room on 191 of 191.
- Every store of the writer is one byte (`*q++ = …`, object-CARES/cares_encode.c lines 48, 53, 63).

## The object
tools/cares_oracle_x86.py (committed with this pin), its sources loaded by path and reused verbatim. Six builds (p1, p2, A1 × A:
ASan -O0 -g, B: ASan -O2 -g), each `-arch x86_64`. ONE run, its output in logs/oracle-cares-x86.out.

## Predictions (each at BOTH builds unless stated)
| id | prediction |
|---|---|
| OA1 | All six builds rc 0; `file` reports x86_64 for each. |
| OA2 | The room equals the proved value on **5471 of 5471** names, for p1, p2 and A1. |
| OA3 | The writer returns the proved `retC (enc s)` on **5280 of 5280** in-domain names for p1, **5471 of 5471** for p2 and for A1. |
| OA4 | p1 off the domain: a WRITE exactly one byte past the room on **191 of 191**. (The named risk at B: an -O2 store widened across the room's end would move ASan's first-fault offset; the writer's stores are single bytes, so it is not expected.) |
| OA5 | p1 and p2 against the arm64-scored model (exact: size, outcome, fault kind, region and offset): **0 disagreements** of 5,471 each. |
| OA6 | The control: A1's x86 rooms scored against p1's proved count `cntS` differ on **exactly 1,369** names (so the room comparison can fail). |
| OA7 | `VERDICT: HOLDS`, exit 0, at the first run; no Lean log; no file that existed before this pin is modified (`git diff --name-only --diff-filter=MDR <pin>^..<the result's commit>` lists 0; with `A`, the control). |

## What a disagreement would mean (a finding, diagnosed before sudo's arm)
An in-domain name where clang's x86-64 code differs from the proved value while the arm64 model agrees is a defect in clang's
x86-64 path, Rosetta, or the C's portability; an OA4/OA5 miss at B alone is about -O2 code generation's first faulting access,
not about the proof (the proof says nothing off the domain).

## What would show this file wrong
any OA line other than predicted; this file edited after the run, except a dated addendum.
