# RESULTS-CJSON-DIFF — STATUS-vir row 888: T's term for cJSON_Minify (row 887's stand-in S2) against native

Scored 2026-12-07 by the 240th vir head against PREDICTIONS-CJSON-DIFF as pinned (35269ed0, 09:56:14 PST). No Lean. Four runs:
the native table (run 1, 09:56:40 to 10:00:35, rc 1, kept as `object-NEXT887/diff888/native-run1.out`); after ADDENDUM 1, the
native table again (run 1b, 10:01:39 to 10:02:24, rc 0, `native.out`, writing `cjson.native.txt`); T against it (run 2,
registered `cjson-diff-888`, ended 10:06:21, rc 0, `diff.out`); the mutants (run 3, registered `cjson-mut-888`, ended 10:14:39,
`mutants.out`). **10 of 11 HOLD (T1 is a reading); N1 FAILED as written, a box stall, re-driven.**

## Verdict
T's term for cJSON_Minify, at row 887's two stand-ins (`void` → `int`, `!` → `== 0`), agrees with the native ASan binary on
**every one of 11,111 strings in each of 18 modes: 199,998 of 199,998.** The cases cover 7,671 clean minifications compared
cell for cell over the whole region, and 3,440 over-reads at the same offset (3,189 at one past the end: an unterminated string
or a string ending in `\`, CVE-2019-11834's class; 251 at two past: an unterminated `/*`, CVE-2019-11835's). In the 9 movechk
modes T reports the 251 two-past reads in the PROBE form, one step early where `json += 2` forms the pointer, exactly as
predicted. The native object (v1.7.10) and S2 agree on all 11,111 once a stall is re-driven, so on this population the stand-ins
keep the object's behaviour. The comparator reds on both mutants of T's `ne`, in exactly the modes that use each handler.
**The r887 page's WRONG IF ("T-vs-native agreement fails on cJSON once its two rules exist") does not fire at the stand-in
level.** The two rules themselves do not exist yet, and this does not test them.

## The predictions, scored
| id | reading | verdict |
|---|---|---|
| N1 | Run 1: both builds rc 0, but **v1.7.10 read HANG on 8 consecutive cases** (`\t"\t` + one of 8 last bytes: 09220920 … 09220961) where S2 read `READ at 5 of a 5-byte region`; 8 DIFFER-BUILD, no table. Re-driven ALONE (redrive8, both builds, 30 s bound): each of the 8 faults at 5 of 5 in 0.13 s on v1.7.10 and on S2. The 8 are the pool's width: a box-level stall held every in-flight process past the 3 s bound (cause unread; one symbolizer process per fault is the likely load). **ADDENDUM 1** below; run 1b: 0 re-driven, 0 DIFFER-BUILD, 0 OTHER, 0 HANG, the table written | **FAILED as written** (instrument); holds on run 1b |
| N2 | Run 1b counts: OK 7,671 · READ at n 3,189 · READ at n + 1 251 · WRITE 0, model.out's exactly. `model_888.py --table` and cjson.native.txt: `cmp` 0 | **HOLDS** (run 1b) |
| N3 | `225c -> … READ at 3 of a 3-byte region`; `2f2a -> … READ at 4 of a 3-byte region`; `- -> OK 00` | **HOLDS** |
| T1 | 18 of 18 ACCEPTED (modes.out at the pin; diff.out repeats it) | reading |
| T2 | `cjson_minify_diff: modes 18, runs 199998, agree 199998, differ 0`; rc 0 | **HOLDS** |
| T3 | PROBE form 251 in each of the 8 D16 movechk=1 modes and in H; 0 in the other 9 | **HOLDS** |
| T4 | No `fuel` and no other stuck state: the native table has no HANG, so either would be a DIFFER, and there are none | **HOLDS** |
| M1 | X0: rc 0, agree 199,998, differ 0 | **HOLDS** |
| M2 | MT1: rc 1, agree 115,230, differ 84,768. The 10 layer modes AGREE 11,111 each; each of the 8 layer=0 modes agrees on 515 only, its first DIFFER the empty string: native OK 00, T `load index fault p=0 i=1` | **HOLDS** |
| M3 | MT2: rc 1, agree 94,038, differ 105,960. The 8 layer=0 modes AGREE 11,111 each; each of the 10 layer modes agrees on 515 only, the empty string first as in M2 | **HOLDS** |

## ADDENDUM 1 (after run 1, before run 1b): the native runner's HANG reading
`run_native_888.py` classified a case as HANG when its process outlived 3 s while 8 ran at once. Run 1 shows that bound is an
instrument, not a reading: 8 cases that fault in 0.13 s alone outlived it together. Two changes, in its docstring: a HANG is
re-driven ALONE with a 30 s bound and kept only if it times out again (the count is printed), and ASan runs with `symbolize=0`
(the READ/WRITE line and the "located K bytes after N-byte region" line need no symbolizer). Run 1b took 45 s against run 1's
3 min 55 s. Nothing in the comparator, the model, the population or the predictions changed.

## Limits (as pinned)
T's own reference interpreter runs the term, not L1/L2's Lean semantics. Strings of length up to 4 over a 10-byte alphabet, one
region, one function. Apple clang -O0 with ASan on this box. The -O2 and x86-64 code are not run here. v1.7.11's rewrite is not
under T. The PROBE form is admitted only in a movechk mode and only at i = o − 1 ≥ n. A real load at o − 1 ≥ n would also read
as agreeing there, but native would have faulted at o − 1 first, and it did not.
