# PREDICTIONS-CJSON-DIFF — STATUS-vir row 888: T's term for cJSON_Minify (row 887's stand-in S2) against native (pinned before the run)

Written 2026-12-07 by the 240th vir head on local branch `brownfield-layer`. No Lean. This is the r887 page's own WRONG IF:
"T-vs-native agreement fails on cJSON once its two rules exist". The two rules do not exist yet. What runs here is row 887's
STAND-IN S2 (`void` → `int`, `!` → `== 0`), the form T already accepts. So this measures T on cJSON's code as T will see it after
those two mechanical rules, and the native side checks that the stand-ins keep the object's behaviour.
**Pinned BEFORE either run.** Three runs follow, each registered:
1. `python3 -I object-NEXT887/diff888/run_native_888.py <scratch> object-NEXT887/diff888/cjson.native.txt`, printout
   `object-NEXT887/diff888/native.out`;
2. `python3 -I tools/cjson_minify_diff.py tools/llvm2s1.py`, printout `object-NEXT887/diff888/diff.out`;
3. `python3 -I tools/cjson_minify_diff_mutants.py "$PWD" <scratch>`, printout `object-NEXT887/diff888/mutants.out`.
**At this pin** (committed beside the tools): `model_888.py` prints `model.out`, and `cjson_minify_diff.py --modes` prints
`modes.out`. The second is translate-only, with no interp and no table.
**The population** (`cases_888.py`) is every string of length 0 to 4 over a 10-byte alphabet: the 4 skipped whitespace bytes,
`/`, `*`, `"`, `\`, `a`, 0xE9. That is 11,111 cases. Each runs in a heap region of exactly strlen + 1 bytes.

| id | prediction | derived from |
|---|---|---|
| N1 | Both native builds compile (rc 0). v1.7.10 (the object, `void`) and S2 agree on all 11,111 cases: 0 DIFFER-BUILD, 0 OTHER, 0 HANG, and the table is written | the stand-ins' claim (row 887) |
| N2 | The native table's outcome counts equal model.out's: **OK 7,671 · READ at offset n 3,189 · READ at n + 1 251 · WRITE 0**. Line for line, `model_888.py --table` equals cjson.native.txt (cmp 0) | model.out at this pin |
| N3 | The CVE inputs: `"\` (225c) READ at 3 of a 3-byte region; `/*` (2f2a) READ at 4 of a 3-byte region; the empty string OK 00 | model.out; row 887's run_minify.out read the first two natively |
| T1 | All 18 modes ACCEPTED: the 16 of D16, plus C (`layer nodefault capvar`) and H (C plus the hardened set) | modes.out at this pin (a reading, not a prediction) |
| T2 | **Every mode agrees on every case: 18 × 11,111 = 199,998 runs, 0 differ**; rc 0 | the claim under test |
| T3 | The PROBE form (T faults at i = o − 1 ≥ n where native reads at o) occurs **exactly 251 times in each of the 9 movechk modes** (the 8 D16 modes with movechk=1, and H, whose movechk_join implies movechk). These are the READ-at-n+1 cases: `json += 2` past an unterminated `/*` forms offset n + 1, and T probes it at n where it is formed. It occurs 0 times in the other 9 modes (the comparator admits it only in a movechk mode) | N2's 251; llvm2s1.py's movechk header |
| T4 | No T run ends in `fuel` or in any stuck state other than `load index fault p=0 i=…` | the population is short; the C has no unbounded loop on a terminated region |
| M1 | X0 (identity mutant): agree 199,998, differ 0, rc 0 | the comparator is deterministic |
| M2 | MT1 (the DEFAULT handler's `ne` → `eq`): rc 1. The 10 layer modes (8 D16 with layer=1, C, H) agree on all 11,111. **Each of the 8 layer=0 modes differs**, and its first DIFFER line is the empty string: native OK 00, T `load index fault p=0 i=1` | the loop test `while (*json)` is `icmp ne i8`; the empty string enters the loop, copies its 0, reads offset 1 |
| M3 | MT2 (the LAYER handler's `ne` → `eq`): rc 1. The 8 layer=0 modes agree on all 11,111. **Each of the 10 layer modes differs**, its first DIFFER line the empty string as in M2 | the same step, in the layer handler |

**Wrong if:** any row above fails as written. A FAIL of T2 is a finding about T on cJSON, and the r887 page's recommendation
must carry it. A FAIL of N1 means the stand-ins change behaviour, and the page's "mechanical" is wrong. A FAIL of N2 alone is a
finding about model_888.py: the native table wins.
**Limits (they ride with the verdict):** T's own reference interpreter (llvm2s1.interp) runs the term, not L1/L2's Lean
semantics. The cases are strings of length up to 4, all in one region, through one function. The native side is Apple clang -O0
with ASan on this box. The object's -O2 and x86-64 code are not run here (that is the oracle's job, after a proof). v1.7.11's
three-function rewrite is not under T (4 defines) and is not compared.
