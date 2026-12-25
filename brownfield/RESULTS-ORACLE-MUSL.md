# RESULTS — STATUS-vir row 868: the bottom edge as a TEST ORACLE, the musl arm (pinned 0e89425e)

Scored by the 233rd vir head on local branch `brownfield-layer`. The order: the population counts by the tool's `--counts` mode
(no build) and the pin with its tool (0e89425e, before any build); the tool's ONE run, logs/oracle-musl-x86.out. No Lean.

**For musl v1.1.2's `__dn_expand` (object-MUSL/dn_expand_fixed.c, the text our chain verifies), clang's x86-64 code returns, on
all 611 census cases, all in DnClaim's domain, the value and dest's cells that `dn_x86j_value` and `dn_x86j_out` prove our compiled
code produces (`dnSpec`, mirrored by tools/dn_spec.py).** Two `-arch x86_64` builds (ASan at -O0 and at -O2) under Rosetta, and
the arm64 build as the native control. The control shows the comparison can fail: the mirror with the clamp at 256 disagrees with
every build on exactly the two cases where it differs from the spec (T3, T4). And v1.1.1's two bugs are present in clang's x86-64
code: the overflow (T1, an ASan WRITE on dest at offset 4) and the hang (T2), at both optimisation levels.

| id | prediction | verdict | the run's line(s) |
|---|---|---|---|
| P1 | 611 cases, 611 in the domain; the control's set exactly T3, T4 | **HOLDS** | "COUNTS: 611 cases (TARGETED 11 + POPULATION 600); in DnClaim's domain 611"; "must disagree on exactly 2: T3 … \| T4 …" |
| P2 | `file`: arm64 for N, x86_64 for A and B | **HOLDS** | "N FILE: Mach-O 64-bit executable arm64 -> OK"; A and B "x86_64 -> OK" |
| P3 | N OM1 611 of 611 | **HOLDS** | "N OM1: 611 of 611 in-domain cases equal the proved value" |
| P4 | A OM1 611 of 611 | **HOLDS** | "A OM1: 611 of 611 …" |
| P5 | B OM1 611 of 611 | **HOLDS** | "B OM1: 611 of 611 …" |
| P6 | OM2 exactly T3, T4 at N, A, B | **HOLDS** | each "OM2: … disagrees on 2: T3 … \| T4 … -> EXACTLY the predicted set" |
| P7 | OM3: T1 `ASAN:heap-buffer-overflow WRITE DEST+4`, T2 `HANG`, at N, A, B | **HOLDS** | each "OM3: v1.1.1 T1 ASAN:heap-buffer-overflow WRITE DEST+4 (the overflow); T2 HANG (the hang)" |
| P8 | VERDICT HOLDS, exit 0, one run | **HOLDS** | "VERDICT: HOLDS"; rc 0 |

**8 of 8 HOLD.** The run took about a minute (fired 06:16 PST, landed 06:17), registered as `oracle-musl-868` and ended rc 0.

## What this does and does not claim
- It DOES claim: on 611 named inputs, all in DnClaim's domain, clang's x86-64 code for the same C, as Rosetta executes it at
  -O0 and at -O2 with ASan, returns the value and writes the cells our x86 theorems prove our code produces, with no ASan fault.
- It does NOT claim the equivalence edge (no simulation; outputs only; 611 inputs: messages of 1 to 12 bytes over a 10-byte
  palette, and 11 targeted cases, two of them 256-byte names). Rosetta is a translator, not an x86-64 processor (arm O2 removes
  that, and waits for an outward word). The x86 theorems are partial: where the binary returns, the value is compared; that every
  in-domain run returns stands at L2 (`dn_total`), at x86 at one instance (D4).
- The 23 hardened theorems of 12-05 had arms (rows 777–780); musl's two now do. Still without one (PRICE-ORACLE-X86-2): the
  c-ares whole's two theorems and the W twin's four (rows 869, 871), and the bytes that `strlcpy_x86j_out` (row 870) and
  `sumcopy_x86j_out` (declined) state.
