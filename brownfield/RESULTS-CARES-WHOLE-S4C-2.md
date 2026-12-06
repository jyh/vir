# RESULTS-CARES-WHOLE-S4C-2 — STATUS-vir row 792 S4c-2: the whole of ares_create_query against CWS.query, every max_udp_size

Written 2026-12-06 by the 188th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S4C-2, pinned at
ddbd1b0 before any build of its objects, with ADDENDUM 1 (c402208) after the green and before the red. Three object logs:
bf-764 (EXIT=1), bf-765 (EXIT=0) and bf-766 (EXIT=1, the red as re-pinned).

## Verdict: 3 HOLD, 1 FALSE (WS4C2-1 as pinned). ROW 792's CLAIM IS PROVED.
**`queryW`: the WHOLE of c-ares ares_create_query 1.12.0, the W twin's hardened term (T's term for it), against
`CWS.query`, for every max_udp_size.** The hypotheses:
- the name's NUL is at z, with 0 ≤ z < 2^31, z < Ln, and NoZ before it;
- every name byte is in 0..255;
- the heap region is the C's own allocation: z + 2 + 12 + 4, + 11 when max_udp_size ≠ 0.

From the entry, with any initial state, no reachable configuration faults, and at EVERY return reached:
- the value is `BitVec.ofInt 32` of query's code;
- *bufp holds query's tag, and *buflenp its length;
- the heap holds query's buffer, or the header and the writer's partial output when the name does not encode.

(Corrected by the same head, before any push: the first line first said "the function returns". `Triple`, in
l2/VIRL2/Logic.lean, is fault-freedom plus partial correctness, so termination is not stated. CARES-WHOLE-SUMMARY says the same.)

Two closed witnesses apply `queryW` to the name "a" (19- and 30-byte regions) with every hypothesis discharged concretely, so
the theorem is not vacuous.

| id | verdict | the measurement |
|---|---|---|
| WS4C2-1 | **FALSE as pinned** | bf-764: `saltbuild EXIT=1`, exactly 2 errors (`unsolved goals`, :150 and :158), both in the witnesses' byte bound. simp took `0 + j` to `j` in the goal but not in the case hypothesis. `queryW1` and `queryW` checked in that same build and printed the standard three axioms. With the split on `j = 0`, bf-765 is green: `saltbuild EXIT=0`, 0 errors, 0 `sorry`, 0 timeout lines; both theorems print [propext, Classical.choice, Quot.sound], and both witnesses elaborate. |
| WS4C2-2′ | **HOLDS** | bf-766: `saltbuild EXIT=1`, exactly 3 errors, each ``Tactic `rfl` failed``, at :64:18 (Hfail), :104:22 (53) and :116:44 (54/55), and 0 timeout lines. The red file is `cmp` 0 to a fresh splice from the fixed text. |
| WS4C2-3 | **HOLDS** | 3 object logs, inside 2–4. |
| WS4C2-4 | **HOLDS** | `git diff --name-only --diff-filter=MDR ddbd1b0^..c402208` lists nothing. The range adds the stage's three files and two logs. |

## Row 792, whole: what it took
| stage | objects | logs | first-build green |
|---|---|---|---|
| S1 | the state, four regions, the smoke lemmas | 3 | no |
| S2 (2 parts) | the label loop, ported from the hardened writer | 6 | — |
| S3a, S3b | the gep-chain and select rules; every shape has a rule | 4 | S3b yes |
| S3c-1, -2a, -2b, -2c, -2d | the loops, header, ".", entry/ENOMEM, the question's tail and the OPT record | 2–8 each | -2c and -2d yes |
| S4a | the exact tail (w52X, w52nX, w54X) | 2 | yes |
| S4c-1, S4c-2 | the composite against `query` | 3 + 3 | no; one slip each, outside the chain |

This head's probes for S3c-2d and S4 are probes 10–15. They took nine builds: bf-748 to bf-751, bf-754, bf-755 and bf-758 to
bf-760. Three were spent: bf-748 and bf-749 (a column-sensitive discharger line) and bf-758 (the simp-zero form). The stage
figures above S3c-2d are quoted from their RESULTS and PRICE addenda, not re-counted here.

## What is NOT claimed
- The term is T's (llvm2s1) for the W twin. The twin replaces three libc calls with source deviations W4–W6, which are checked
  natively by tools/cares_w_check.py. The C source itself is not verified.
- The heap is a caller-provided region (`--heap-cap`, TRUSTED): a fresh region of the size asked. The NULL path and `free` are
  outside the model.
- The x86 lowering of this whole is a separate row (O2/O3 are paris's).
