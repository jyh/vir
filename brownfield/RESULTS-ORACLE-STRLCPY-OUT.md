# RESULTS — STATUS-vir row 870: strlcpy's OUTPUT BYTES at x86 as a TEST ORACLE (pinned bd5454b1)

Scored by the 233rd vir head on local branch `brownfield-layer`. The order: `--counts` (no build) and the pin with its tool and
new driver (bd5454b1, before any build); the tool's ONE run, logs/oracle-strlcpy-out-x86.out (foreground, seconds). No Lean.

**On all 1,008 cases, clang's x86-64 code for OpenBSD strlcpy, under Rosetta at -O0 and -O2 with ASan, returns L and leaves every
one of dst's cells as `strlcpy_x86j_out` states our compiled code leaves them (`cpy`); the arm64 build the same.** Row 780's arm
compared the return only; with this one the bytes that `strlcpy_x86j_out` states are tested too. The two spec mutants show the
byte comparison can fail: without the terminating zero (NONUL) and with no room left for it (TRUNC), each disagrees with every
build on exactly its predicted set.

| id | prediction | verdict | the run's line(s) |
|---|---|---|---|
| P1 | TIE 1 · 1 · 1; 1,008 in the domain; controls 832 · 360 | **HOLDS** | "TIE: cpy's definition 1 time(s) …, cpyAt's 1 …, the conclusion's cpy term 1 …"; "1008 cases, in the domain 1008"; "NONUL 832 · TRUNC 360" |
| P2 | `file` arm64 for N, x86_64 for A and B | **HOLDS** | "N FILE: rc=0; Mach-O 64-bit executable arm64 -> OK"; A and B "x86_64 -> OK" |
| P3 | each run rc 0, no ASan report, 1,008 rows | **HOLDS** | no "RUN: … REFUSED" line |
| P4 | OS1 1,008 of 1,008 at N, A, B | **HOLDS** | "N OS1: 1008 of 1008 cases return L and leave every dst cell as cpy states"; A, B the same |
| P5 | OS2 NONUL exactly 832, TRUNC exactly 360, at each build | **HOLDS** | six "OS2 …: disagrees on … -> EXACTLY the predicted set" lines |
| P6 | VERDICT HOLDS, exit 0, one run | **HOLDS** | "VERDICT: HOLDS"; rc 0 |

**6 of 6 HOLD.**

## What this does and does not claim
- It DOES claim: on 1,008 named inputs (L 0..20, four patterns, two source tails, six dsizes with dst exactly dsize cells),
  clang's x86-64 code returns L and writes dst exactly as our x86 theorem states our code writes it, with no ASan fault.
- It does NOT claim the equivalence edge; Rosetta is a translator, not a processor; the transcription of `cpy` is tied to the
  Lean text by counts, and checked by these runs, not proved equal to it.
- Still without an arm (PRICE-ORACLE-X86-2): the W twin's four theorems (row 871); `sumcopy_x86j_out`'s bytes are declined
  (its region stands for the function's stack buffer).
