# PREDICTIONS-ORACLE-MUSL-M2 — STATUS-vir row 884: the oracle arm for musl's agent fix M2 (pinned before the run)

Written 2026-12-07 by the 238th vir head on local branch `brownfield-layer`, per PRICE-ORACLE-MUSL-M2 (beside this file).
**Pinned BEFORE the one run** of `python3 -I tools/musl_m2_oracle_x86.py <scratch OUTDIR>`. The printout will be committed as
`logs/oracle-musl-m2-884.out`. The run is registered `oracle-musl-m2-884`. No Lean.

| id | prediction |
|---|---|
| P1 | `--counts` (at this pin) prints "616 cases (TARGETED 11 + POPULATION 600 + EXTRA 5); in DnClaim's domain 616", and the noself control must disagree on exactly 25. The run prints the same two lines first. |
| P2 | All three builds compile. `file` reads arm64 for N and x86_64 for A and B: three `FILE: … -> OK` lines. |
| P3 | N (arm64, ASan -O0): OM1 616 of 616, as dn_spec --nativeM2 read at row 864 (logs/m864-nativeM2.out, "0 of 616 differ"). |
| P4 | A (`-arch x86_64`, ASan -O0, Rosetta): OM1 **616 of 616**. |
| P5 | B (`-arch x86_64`, ASan -O2, Rosetta): OM1 **616 of 616**. |
| P6 | OM2 at each of N, A and B: the noself control disagrees on EXACTLY the 25 cases --counts names ("EXACTLY the predicted set"). The comparison can fail, and it fails where the spec is changed. |
| P7 | OM3 at each of N, A and B: v1.1.1's T1 reads `ASAN:heap-buffer-overflow WRITE DEST+4` and T2 reads `HANG`, as at row 868 on the same v1.1.1 object and flags. |
| P8 | VERDICT HOLDS, exit 0, at the ONE run. |

**If P4 or P5 fails:** the disagreeing cases are printed (at most ten per build). The finding is clang's x86-64 code (or
Rosetta) against the proved value on those inputs. It is recorded and not rerun to green.
