# RESULTS — STATUS-vir row 869: the bottom edge as a TEST ORACLE, the c-ares whole (pinned 16d3acf5)

Scored by the 233rd vir head on local branch `brownfield-layer`. The order: the population counts by the tool's `--counts` mode
(no build) and the pin with its tool (16d3acf5, before any build); the tool's ONE run, logs/oracle-cares-whole-x86.out. No Lean.

**For the whole of c-ares `ares_create_query` 1.12.0, clang's x86-64 code returns, on all 21,908 census cases, the return code,
*buflenp, *bufp's tag and every buffer byte that `cares_whole_x86j_value` and `cares_whole_x86j_out` prove our compiled code
produces (`CWS.query`, mirrored by tools/cares_whole_spec.py).** Built from the W file (whose IR T reads) AND the verbatim
function, each `-arch x86_64` with ASan at -O0 and at -O2, under Rosetta; the arm64 verbatim as the native control. The controls
show the comparison can fail where it matters: the three mirror mutants (M1, M2: header bytes; M3: the 255-byte boundary)
disagree with every build on exactly their predicted sets.

| id | prediction | verdict | the run's line(s) |
|---|---|---|---|
| P1 | 21,908 cases, all in the domain; controls 7,034 · 7,034 · 8 | **HOLDS** | "COUNTS: 5477 names (longest 255 bytes), 21908 cases; in the domain (…): 21908"; "M1 7034 · M2 7034 · M3 8" |
| P2 | five builds; arm64 for N-V, x86_64 for the four others | **HOLDS** | five "FILE (…): Mach-O 64-bit executable … -> OK" lines |
| P3 | each run rc 0, no ASan report, 21,908 rows | **HOLDS** | no "RUN: … REFUSED" line |
| P4 | N-V OC1 21,908 of 21,908 | **HOLDS** | "N-V OC1: 21908 of 21908 cases equal the mirror (rc, *buflenp, *bufp, every byte)" |
| P5 | A-W, A-V OC1 21,908 of 21,908 | **HOLDS** | "A-W OC1: 21908 of 21908 …"; "A-V OC1: 21908 of 21908 …" |
| P6 | B-W, B-V OC1 21,908 of 21,908 | **HOLDS** | "B-W OC1: 21908 of 21908 …"; "B-V OC1: 21908 of 21908 …" |
| P7 | OC2 at each build: M1, M2, M3 exactly their sets | **HOLDS** | fifteen "OC2 M…: disagrees on … -> EXACTLY the predicted set" lines |
| P8 | VERDICT HOLDS, exit 0, one run | **HOLDS** | "VERDICT: HOLDS"; rc 0 |

**8 of 8 HOLD.** The run took seconds (each build runs one process over every case), registered as `oracle-cw-869`, ended rc 0.

## What this does and does not claim
- It DOES claim: on 21,908 named inputs, clang's x86-64 code for both the W file and the verbatim function, as Rosetta executes
  it at -O0 and -O2 with ASan, produces the return code, length, pointer tag and buffer bytes our x86 theorems prove our code
  produces, with no ASan fault.
- It does NOT claim the equivalence edge (no simulation; outputs only; cares_native's names and six boundary names, not every C
  string). Rosetta is a translator, not a processor. The theorems' heap is a CAPABILITY (T's `--heap-cap`) where the C calls
  malloc: the comparison is of values, and the allocator's NULL is outside the spec. The theorems are partial: the value is
  compared where the binary returns.
- Still without an arm (PRICE-ORACLE-X86-2): the W twin's four theorems (row 871) and the bytes of `strlcpy_x86j_out` (row 870)
  and `sumcopy_x86j_out` (declined).
