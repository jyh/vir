# PRICE — the square's bottom edge as a TEST ORACLE first (STATUS-vir row 775)

Written 2026-12-05 by the 183rd vir head on local branch `brownfield-layer`. No Lean. A price, not a result: every measurement
below is one this note's tool reran (logs/oracle-x86-probe.out) or a figure quoted from the log named beside it.

## The question
The square (seat brief of 2026-11-28 on the square) has one edge nobody has touched: the equivalence of clang's x86-64 with
ours, an agent-proposed simulation checked against x86lean. The brief prices it as the most expensive edge, "so clang's binary is
first a test oracle on a corpus". RESULTS-TYPED-PROBE-B: "The square's bottom edge, the equivalence with clang's bytes, is not
attempted." This note prices the test-oracle form, and says what it would and would not claim.

## Why the oracle is cheap here
**Our side need not be executed.** Each of the 23 hardened x86 headline theorems (HEADLINES-BROWNFIELD-X86-HARDENED.tsv, all 23
GROUNDED since row 774) states what OUR compiled code returns on every input in its domain: the spec's value, or the resource exit.
So the oracle compares clang's x86-64 binary against the PROVED value on each census input. Checked for crc32: `crc32_x86j`
(S2B/X86Cvj.lean:44) concludes with `crc32Val`, the very function tools/crc32_native.py transcribes from CrcSpec.lean.
Where clang's binary agrees with the proved value on an input, it agrees with ours there, unless ours takes the resource exit
(the theorems' second disjunct; the main sides rule it out only at their witness inputs).

## Measured for this note (tools/oracle_x86_probe.py; logs/oracle-x86-probe.out, VERDICT HOLDS; its red logs/oracle-x86-probe-red.out)
- P1: `/usr/bin/arch -x86_64 /usr/bin/uname -m` prints `x86_64` (natively `arm64`): Rosetta is present.
- P2: Apple clang 21 `-arch x86_64` builds a "Mach-O 64-bit executable x86_64" that runs under Rosetta and prints its own
  `__x86_64__` branch.
- P3, P4: x86-64 ASan runs under Rosetta, and DETECTS: a planted one-byte heap overflow (controls/oracle-x86/overflow_x86.c) is
  reported as "WRITE of size 1" and "0 bytes after 4-byte region", rc ≠ 0. The red: the same tool with that control replaced by
  the clean program reads P4 FAIL, exit 1.
- x86lean (its public README at 9ff3f10, read, not built): "No decoder yet." (decoding is trusted to Intel XED), and "no
  co-simulation of `step` with hardware has been run".

## The arms
| arm | what | needs | price |
|---|---|---|---|
| **O1** (recommended) | clang `-arch x86_64` under Rosetta against the PROVED value, on each program's EXISTING census, at the native harness's flags (ASan, -O0) AND at -O2 (no ASan: nearer the build that ships) | one new tool per harness, loading the harness by path (the pattern of tools/crc32_native_mutagree.py); no harness edited | per program: one tool and one run, minutes to an hour; **no Lean logs** |
| O2 | O1's binaries on an x86-64 PROCESSOR (a hosted runner, as x86lean's hardware referee uses) | a CI step outside this box | outward: the helm's or his word first; not priced |
| O3 | clang's bytes executed IN x86lean beside ours: the edge's test form at instruction level | a decoder (none; XED is trusted) | paris's lane ("the x86 edge, later"); not priced here |

**O1, per program** (the census figures quoted from the native logs):

| program | its x86 headline theorems | native harness | census | the proved value compared |
|---|---|---|---|---|
| crc32 | `crc32_x86j`, `crc32_x86j_of_gen` (2) | tools/crc32_native.py | logs/crc32-native.out: "1025 cases, 1025 equal to the spec" | CrcSpec's `crc32Val` |
| c-ares | the count, size, fixed and p1 values, both version theorems, A1's two (8) | tools/cares_native.py, cares_fix_candidates.py | logs/cand761-cares-fix.out: "T disagrees with native on 0 of 5471" | each version's count, and the writer's `retC (enc s)` |
| sudo unescape | p2, p1, m2, B1 and the version theorems (9) | tools/sudo_item5.py, sudo_fix_candidates.py | logs/sudo704-item5.log: "t cases run 20202" | `vT` and the bytes written |
| adler, strlcpy, sumcopy | `adler_x86j`, `strlcpy_x86j` (+ `_of_gen`), `sumcopy_x86j` (4) | none (no tool here both names the program and invokes clang) | a census is new work | each spec |

Estimate for O1 over crc32, c-ares and sudo (19 of the 23 theorems): three tools, three runs, 3–6 hours; the last four need a census
each first.

## What an agreement would claim, and what it would not
- It WOULD claim: on N named inputs, clang's x86-64 code for the same C, as Rosetta executes it, returns the value our x86
  theorems prove our code returns, with no ASan fault: the square's two bottom corners agree on outputs over a corpus.
- It would NOT claim the equivalence edge: no simulation, outputs only, finitely many inputs.
- Rosetta TRANSLATES x86-64 to arm64: an agreement is with Rosetta's execution of clang's bytes, not an x86-64 processor (O2
  removes that). The native arm64 runs already agree with the spec (crc32) or with T (c-ares, sudo) (the logs above), so O1's
  new reach is clang's x86-64 back end, the x86-64 ABI, the second flag set, and (for c-ares and sudo) a comparison against the
  proved value itself rather than against T.
- Outside a theorem's domain (c-ares names past 2^31 bytes, sudo's under-sized callers), nothing is compared to a proved value.

## Recommendation
**O1, crc32 first** (STATUS-vir row 777, now unblocked: it needs no x86lean build): a tool that loads crc32_native.py by path,
builds the same C with `-arch x86_64` at the harness's flags and at -O2, runs the 1,025 cases under Rosetta, and compares each to
the spec; predictions pinned before the first run, among them that the harness's native table mutant (crc_table[1] ^ 1) differs on
the same 199 of 1,025 cases as on arm64 (logs/crc32-native.out, CN4 (ii)), at both flag sets. Then c-ares, then sudo. O2 waits
for an outward word; O3 is paris's.
