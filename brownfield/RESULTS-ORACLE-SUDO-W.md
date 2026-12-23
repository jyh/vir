# RESULTS — STATUS-vir row 871: the bottom edge as a TEST ORACLE, sudo set_cmnd's W twin (pinned 2b0397c8)

Scored by the 233rd vir head on local branch `brownfield-layer`. The order: `--counts` (no build) and the pin with its tool and
batch driver (2b0397c8, before any build); the tool's ONE run, logs/oracle-sudo-w-x86.out (foreground, under a minute). No Lean.

**On all 49,686 census cases, clang's x86-64 code for the FIXED W twin, under Rosetta at -O0 and -O2 with ASan, returns a
non-NULL buffer holding exactly `(joinW …).dropLast ++ [0]`, as `unesc_w_x86j_value` and `unesc_w_x86j_out` prove our compiled
code does; the arm64 build the same.** ⚖️ The helm's condition (@130,049,419) rides it: our theorems' caller holds TAGS under
`--in-tag`, the native caller here real pointers; the bytes compared do not depend on how the arguments are named. The controls
show the comparison can fail: arguments copied raw (NOUNESC) and no separating space (NOSEP) each disagree with every build on
exactly their predicted sets. And the CVE's pair holds on clang's x86-64 code: 1.9.5p1's form reads past `a\`'s block, the fixed
form returns `a\` whole.

| id | prediction | verdict | the run's line(s) |
|---|---|---|---|
| P1 | TIE 1 · 1 · 1; 49,686 in the domain; controls 4,806 · 33,124 | **HOLDS** | "TIE: unesc 1 time(s) …, joinW 1 …, the conclusion term 1 …"; "49686 cases …; in the domain 49686"; "NOUNESC 4806 · NOSEP 33124" |
| P2 | `file` arm64 for N, x86_64 for A and B | **HOLDS** | "N FILE: Mach-O 64-bit executable arm64 -> OK"; A and B "x86_64 -> OK" |
| P3 | each batch run rc 0, no ASan report, 49,686 rows | **HOLDS** | no "RUN: … REFUSED" line |
| P4 | OW1 49,686 of 49,686 at N, A, B | **HOLDS** | "N OW1: 49686 of 49686 cases return the spec's bytes (STR, every byte through the NUL)"; A, B the same |
| P5 | OW2 NOUNESC exactly 4,806, NOSEP exactly 33,124, at each build | **HOLDS** | six "OW2 …: disagrees on … -> EXACTLY the predicted set" lines |
| P6 | OW3: p1 READ at 3 of a 3-byte region; p2 `STR 61,5c,00`, at each build | **HOLDS** | each "OW3: p1 on `a\`: ASAN:heap-buffer-overflow READ at 3 of a 3-byte region; p2: STR 61,5c,00 -> the CVE pair" |
| P7 | VERDICT HOLDS, exit 0, one run | **HOLDS** | "VERDICT: HOLDS"; rc 0 |

**7 of 7 HOLD.**

## What this does and does not claim
- It DOES claim: on 49,686 named inputs (strings of 0 to 2 bytes over a 9-byte alphabet of letters, backslashes, spaces, control
  and high bytes; 1 to 3 arguments), clang's x86-64 code for the fixed W twin returns the bytes our x86 theorems prove our code
  returns, with no ASan fault, and the freed buffer was the malloc's own (offset 0).
- It does NOT claim the equivalence edge, nor byte-for-byte sudo's caller (the helm's condition). Rosetta is a translator, not
  a processor. The heap's cells past the list (the malloc's own) are not compared. The theorems are partial.
- With this arm every program proved through x86 has an oracle arm (PRICE-ORACLE-X86-2's four run, rows 868–871); the bytes of
  `sumcopy_x86j_out` stay declined (its region is the function's stack buffer). **[True when written. Since rows 875–877 (the
  same day), musl's agent fix M2 is proved through x86 and has no arm: RESULTS-ORACLE-MUSL builds v1.1.1 and v1.1.2 only.
  Found at row 883; the arm is row 884.] [Closed the same evening: RESULTS-ORACLE-MUSL-M2, 8 of 8 HOLD, 616 of 616 at -O0
  and -O2, so the sentence holds again.]**
