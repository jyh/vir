# PREDICTIONS — strlcpy's OUTPUT BYTES at x86 as a TEST ORACLE (STATUS-vir row 870; PRICE-ORACLE-X86-2 arm S)

Pinned 2026-12-07 by the 233rd vir head on local branch `brownfield-layer`, BEFORE any binary of this arm is built. The tool is
tools/strlcpy_out_oracle_x86.py, with a NEW driver controls/strlcpy-native/main_strlcpy_out.c (row 780's driver, unchanged beside
it, printing dst's cells too); both committed with this file. Its `--counts` mode (no build) printed P1. It runs ONCE,
`python3 -I tools/strlcpy_out_oracle_x86.py OUTDIR` from brownfield/, its output kept as logs/oracle-strlcpy-out-x86.out. No Lean.

**The claim tested:** on each census case, clang's x86-64 code for OpenBSD strlcpy (object-STRLCPY/strlcpy.c), as Rosetta executes
it, returns L and leaves every one of dst's Ld cells as `strlcpy_x86j_out` states our compiled code leaves them:
`cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd` (GreenStrlcpyV2.lean), transcribed and tied to the Lean text by three TIE counts.

| id | prediction |
|---|---|
| P1 | `--counts` (at this pin): TIE 1 · 1 · 1; "1008 cases, in the domain 1008"; the controls must disagree on exactly "NONUL 832 · TRUNC 360" (checked on a second axis: 832 = the cases with dsize > 0; 360 = dsize > 0 and L ≥ dsize). The run prints the same lines first. |
| P2 | All three builds compile; `file` arm64 for N, x86_64 for A and B. |
| P3 | Each run exits 0, no ASan report, 1,008 rows. |
| P4 | N, A, B: OS1 **1,008 of 1,008** each (the return L, and every dst cell as `cpy` states). |
| P5 | OS2 at each build: NONUL exactly its 832, TRUNC exactly its 360 ("EXACTLY the predicted set"). |
| P6 | VERDICT HOLDS, exit 0, at the ONE run. |

**What a HOLD would not claim:** Rosetta is a translator, not an x86-64 processor; 1,008 cases (L 0..20, four patterns, two
tails, six dsizes, Ld = dsize exactly), not every input; the TIE is textual (the transcription is checked by these runs, not
proved equal to the Lean definition).
