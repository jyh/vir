# PREDICTIONS — the bottom edge as a TEST ORACLE, the musl arm (STATUS-vir row 868; PRICE-ORACLE-X86-2 arm M)

Pinned 2026-12-07 by the 233rd vir head on local branch `brownfield-layer`, BEFORE any binary of this arm is built. The tool is
tools/musl_oracle_x86.py (committed with this file); its `--counts` mode (no build, no run) printed the population figures in P1.
It runs ONCE, `python3 -I tools/musl_oracle_x86.py OUTDIR` from brownfield/, its output kept as logs/oracle-musl-x86.out. No Lean.

**The claim tested:** on each census input in DnClaim's domain, clang's x86-64 code for musl v1.1.2's `__dn_expand`
(object-MUSL/dn_expand_fixed.c, the text our chain verifies), as Rosetta executes it, returns the value and leaves dest holding the
cells that `dn_x86j_value` and `dn_x86j_out` prove our compiled code produces (`dnSpec`, mirrored by tools/dn_spec.py `spec`).

| id | prediction |
|---|---|
| P1 | `--counts` (at this pin): "611 cases (TARGETED 11 + POPULATION 600); in DnClaim's domain 611"; the clamp-256 control must disagree on exactly 2, T3 and T4. The run prints the same two lines first. |
| P2 | All three builds compile; `file` reads arm64 for N and x86_64 for A and B (three `FILE: … -> OK` lines). |
| P3 | N (arm64, ASan -O0): OM1 611 of 611, as dn_spec --native read (object-MUSL/dn-spec-843.out, "611 cases, 0 disagree"). |
| P4 | A (`-arch x86_64`, ASan -O0, Rosetta): OM1 **611 of 611**. |
| P5 | B (`-arch x86_64`, ASan -O2, Rosetta): OM1 **611 of 611**. |
| P6 | OM2 at each of N, A, B: the clamp-256 control disagrees on EXACTLY T3 and T4 ("EXACTLY the predicted set"): the comparison can fail, and fails where the spec is changed. |
| P7 | OM3 at each of N, A, B: v1.1.1's T1 reads `ASAN:heap-buffer-overflow WRITE DEST+4` and T2 reads `HANG`, the two bugs present in clang's x86-64 code too. At -O2 the HANG is expected because `for (;;)` has a constant controlling expression, so C11 6.8.5p6 does not let the compiler assume the loop ends. |
| P8 | VERDICT HOLDS, exit 0, at the ONE run. |

**What a HOLD would not claim** (PRICE-ORACLE-X86's limits): Rosetta is a translator, not an x86-64 processor; 611 inputs, not a
simulation; the x86 theorems are partial, so the value is compared where the binary returns; nothing is compared off the domain.
