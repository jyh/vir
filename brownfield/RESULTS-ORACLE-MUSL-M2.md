# RESULTS-ORACLE-MUSL-M2 — STATUS-vir row 884: the oracle arm for musl's agent fix M2

Scored 2026-12-07 by the 238th vir head against PREDICTIONS-ORACLE-MUSL-M2 as pinned (1e87b3c6). There was ONE run of
`python3 -I tools/musl_m2_oracle_x86.py <scratch>`, registered as `oracle-musl-m2-884`, ended rc 0. It ran in about 53 s
(by the runner's pid and rc files, 08:52:00 to 08:52:53 PST). Printout: `logs/oracle-musl-m2-884.out`. **8 of 8 HOLD.**

## Verdict
clang's x86-64 code for musl's agent-written fix M2 (`object-MUSL/dn_expand_m2.c`), at -O0 and at -O2 with ASan under
Rosetta, returns the value `dnM2_x86j_value` and `dnM2_x86j_out` prove (`dnSpecM2` at `dnBoundM2`). That is the return and
every dest cell, on all 616 in-domain cases at each of the three builds. The control, the mirror with v1.1.1's pointer bound
put back, disagrees on exactly the 25 cases derived from the population before the run, at each build. v1.1.1's overflow
and hang appear in each build. **With this arm, every program proved through x86 has an oracle arm again.** The bytes of
`sumcopy_x86j_out` stay declined, as before.

## The predictions, scored
| id | reading | verdict |
|---|---|---|
| P1 | The run's first two lines are byte-equal to `logs/oracle-musl-m2-884-counts.out` (`--counts` at the pin): 616 cases (11 + 600 + 5), 616 in domain; the noself control must disagree on exactly 25 | **HOLDS** |
| P2 | `N FILE: Mach-O 64-bit executable arm64 -> OK`; `A FILE` and `B FILE`: `Mach-O 64-bit executable x86_64 -> OK` | **HOLDS** |
| P3 | N OM1: 616 of 616 | **HOLDS** |
| P4 | A OM1: **616 of 616** | **HOLDS** |
| P5 | B OM1: **616 of 616** | **HOLDS** |
| P6 | OM2 at N, A and B: disagrees on 25, "EXACTLY the predicted set" (21 population cases, T2, T11, X2, X4) | **HOLDS** |
| P7 | OM3 at N, A and B: T1 `ASAN:heap-buffer-overflow WRITE DEST+4 (the overflow)`; T2 `HANG (the hang)` | **HOLDS** |
| P8 | `VERDICT: HOLDS`; the tool's rc 0 (the runner's `TOOL-RC=0`) | **HOLDS** |

## What it does and does not show
- The control can fail, and it fails exactly where the spec changes. Its 25 were also read at row 864 by another instrument:
  the native arm64 object scored by musl_fix_candidates' K-room model (`logs/m864-nativeM2-noself.out`, 25 of 616).
- It is a TEST of the bottom edge, not the equivalence edge. Rosetta translates x86-64; it is not a processor. The 616
  inputs are a corpus. The x86 theorems are partial (termination at x86 at D4 only; on every input only at L2, `dnM2_total`).
- The run printout carries no absolute path.
