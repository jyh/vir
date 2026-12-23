# STATUS-vir row 552: D6's VALUE spec against the NATIVE C — results against PREDICTIONS-SUDO-D6-NATIVE (d66aa7d)

Written 2026-12-01 by the 123rd vir head on local branch `brownfield-layer`. The order of commits:
- predictions (d66aa7d);
- the instruments, object-SUDO/main_d6.c and tools/sudo_d6_native.py (c775318);
- then the runs: logs/d6-native-cap.out (the cap) and logs/d6-native.out (the check).

The scratch for the binaries and cases.txt is ~/bench-dry/vir-d6-native/; it is not committed.

## The result
**The claim proved about T's term holds of the C program itself, on every one of 40,403 generated cases.** unesc_packed_value's
spec (Seg's least zeros, joinS, vOfP, hOfP, unesc, isSp, read in Python from the Lean definitions) was checked against
`unescape_packed_fixed.c`. The C was compiled natively at -O0 with ASan and run with exact-size allocations, so a byte past either
buffer would be reported. On every case the spec gives both the result (user_args or NULL) and every cell of user_args.

This is the check that does not pass through T: T is untrusted, and the Lean claim reached the C only through it.

## Scores
| id | measured (logs/d6-native.out) | verdict |
|---|---|---|
| DN1 | p2's batch run: rc 0, 40,403 result lines, **0 ASan reports**. **The spec mismatches 0 of 40,403.** N = 40,403 = 10,101 inputs × 4 sizes − 1, deduplicated: at \|S\| = 1, the sizes 0 and \|S\| − 1 coincide. | **HOLDS** |
| DN2 | The spec mutants are caught on the same native output: **nonul** (success arm without the NUL) 20,202 mismatches; **split** (\|S\| < D) 10,101 (the \|S\| = D cases); **unesc** (every backslash kept) 3,397. The unmutated spec gives 0. | **HOLDS** |
| DN3 | p1 V1: ASan's first report is a **READ of size 1 at from+4** (rc −6). p1 V2: a **WRITE of size 1 at user_args+4** (rc −6). p1 V3: RESULT UA [97, 32, 98, 0], equal to the spec. p2 gives RESULT UA on V1, V2 and V3, each equal to the spec. These are the cells of T's interpreter (logs/t548-witness.out) and of RefuteUnescD6's stuck states. On V2, T's term faults at the probe of user_args[4] and the native binary faults at the write to it. | **HOLDS** |
| DN4 | Every alphabet byte is the last byte of some argument in 2,211 inputs, the backslash (92) among them. Each size choice occurs 10,101 times before deduplication. Per (k, result): k = 1 has 1,640 UA and 1,639 NULL; k = 2 has 16,562 and 16,562; k = 3 has 2,000 and 2,000. | **HOLDS** |
| DN5 | main_d6.c is 61 lines (≤ 70) and sudo_d6_native.py is 197 (≤ 220). No Lean, no T change, no library line. **The RSS cap binds first:** `CAP_MB=64 … --cap` exits 9 at 66 MB (logs/d6-native-cap.out). The real run's peak is 56 MB (cap 2,048). Each run is one process at a time. Swap was 3,410.38 MB before and after. | **HOLDS** |

**Row 552 whole: 5 of 5 predictions HOLD.**

## What this does NOT claim
- That the population is exhaustive. It covers arguments up to length 3 (k = 1), 2 (k = 2) and 1 (k = 3), over a 9-byte alphabet
  chosen at the isspace boundaries. The Lean theorem covers every input. This check covers the C on these cases, at -O0, with this
  compiler (Apple clang 21.0.0).
- Anything about optimized builds, or about sudo's real caller (the upstream av[] loop needs G1; SURVEY-SUDO).

**What would show this file wrong:** a figure that does not re-drive by `python3 tools/sudo_d6_native.py <new dir>` at c775318.
