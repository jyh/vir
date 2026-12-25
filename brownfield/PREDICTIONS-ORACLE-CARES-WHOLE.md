# PREDICTIONS — the bottom edge as a TEST ORACLE, the c-ares whole (STATUS-vir row 869; PRICE-ORACLE-X86-2 arm C)

Pinned 2026-12-07 by the 233rd vir head on local branch `brownfield-layer`, BEFORE any binary of this arm is built. The tool is
tools/cares_whole_oracle_x86.py (committed with this file); its `--counts` mode (no build, no run) printed the figures in P1. It
runs ONCE, `python3 -I tools/cares_whole_oracle_x86.py OUTDIR` from brownfield/, its output kept as logs/oracle-cares-whole-x86.out.
No Lean.

**The claim tested:** on each census case, clang's x86-64 code for the whole of c-ares `ares_create_query` 1.12.0, as Rosetta
executes it, returns the code, *buflenp, *bufp's tag and buffer bytes that `cares_whole_x86j_value` and `cares_whole_x86j_out`
prove our compiled code produces (`CWS.query`, mirrored by tools/cares_whole_spec.py `query`). Built from BOTH the W file
(object-CARES/cares_create_query_w.c, whose IR T reads) and the verbatim function (cares_create_query_whole.c).

| id | prediction |
|---|---|
| P1 | `--counts` (at this pin): "5477 names (longest 255 bytes), 21908 cases; in the domain (…): 21908"; the controls must disagree on exactly "M1 7034 · M2 7034 · M3 8" (row 791's log, logs/cares-whole-spec.out, read the same three counts natively). The run prints the same two lines first. |
| P2 | All five builds compile; `file` reads arm64 for N-V and x86_64 for A-W, A-V, B-W and B-V (five `-> OK` lines). |
| P3 | Each build's run exits 0 with no ASan report and prints 21,908 rows (no `RUN: … REFUSED` line). |
| P4 | N-V (arm64, ASan -O0, the verbatim): OC1 21,908 of 21,908, reproducing row 791's "cases=21908 disagreements=0". |
| P5 | A-W and A-V (`-arch x86_64`, ASan -O0, Rosetta): OC1 **21,908 of 21,908** each. |
| P6 | B-W and B-V (`-arch x86_64`, ASan -O2, Rosetta): OC1 **21,908 of 21,908** each. |
| P7 | OC2 at each of the five builds: M1, M2 and M3 each disagree on EXACTLY their predicted sets (7,034, 7,034 and 8 cases): the comparison can fail, header bytes (M1, M2) and the 255-byte boundary (M3) included. |
| P8 | VERDICT HOLDS, exit 0, at the ONE run. |

**What a HOLD would not claim** (PRICE-ORACLE-X86's limits): Rosetta is a translator, not an x86-64 processor; 21,908 cases over
cares_native's names plus six boundary names, not every C string; the allocator's NULL is outside the spec; the x86 theorems are
partial (the value is compared where the binary returns); their heap is a capability where the C calls malloc.
