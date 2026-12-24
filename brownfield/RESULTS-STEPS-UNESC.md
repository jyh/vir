# RESULTS-STEPS-UNESC: how soon sudo's compiled fixed unescape loop returns (row 1017)

Scored 2026-12-20 by the 307th vir head against PREDICTIONS-STEPS-UNESC.md, pinned at 9437580e (02:47:00 -0800) before any line of
the generator or the instance. The order: the pin commit holds the claims model (probes/steps2/unesc_claims.py, written by an
executor from the row's brief) and its two outputs, and no generator, instance or controls file; mk_uj_steps.py was written after
it. Every build below is judged by its `saltbuild EXIT` line.

**In one line.** On exactly the premises of `unesc_x86j_reaches` (TotalUj.lean; compared as text by mk_uj_steps.py, with
`dn_x86j_value_reaches` as the control that must differ), sudo 1.9.5p2's fixed unescape loop, compiled with size and k as
constants of the program, reaches within **22,121 + 19,187 · Lf** steps of the x86 model a state that holds the value it returns,
Lf the from capability's length (`unesc_x86j_steps`, Brownfield/S2B/X86UjSteps.lean:72, bf-1272; the file rebuilt at bf-1275 after the read's F1, its header only). It says nothing of the
machine's memory besides. Its axioms: propext, Classical.choice, Quot.sound. As for every result of this layer, the code is T's
reading (tools/llvm2s1.py) of clang -O0's output, and T and clang are trusted.

## What is proved
| theorem | what it says | build |
|---|---|---|
| `uj_labels` | StepsCheckK's `labelsK` accepts the 19 claims, size and k variables (by the kernel) | bf-1272, [propext] |
| `uj_start` | the main code reaches label 0 at a price of 90, its word 1 (Lf) the length | bf-1272, [propext] |
| `uj_cheap` | every run of the word program costs at most 90 + 22,028 + 19,187 · d, d from the length word | bf-1272, three axioms |
| `unesc_x86j_steps` | the line above | bf-1272, three axioms |
| `uj_ux1`, `uj_ux2`, `uj_ux3` | the three controls, each `refusedK … =` the model's list | bf-1273, [propext] |
| `unesc_x86j_steps_at` | the theorem applied to closed arguments (ClosedUjSteps.lean, by mk_closed_steps.py's `unesc` mode from ClosedUj.lean's `unesc_x86j_reaches_at`) | bf-1274, three axioms |

## The predictions, scored
| | prediction | verdict | evidence |
|---|---|---|---|
| US1 | StepsCheckK accepts the 19 claims as they stand, at the first build that checks them; no checker line edited, no rule added | **HOLDS** | bf-1272 EXIT=0, err 0; `git diff 9437580e` of StepsCheck.lean, StepsCheck2.lean, StepsCheckL.lean, StepsCheckK.lean: empty |
| US2 | `startL` = `some (90, 0, w)`, the length word at position 1 | **HOLDS** | `uj_start`, bf-1272 (w = `BitVec.ofInt 64 size`) |
| US3 | within 22,121 + 19,187 · Lf, on exactly unesc_x86j_reaches's premises, none added | **HOLDS** | `unesc_x86j_steps`, bf-1272; mk_uj_steps.out: premises EQUAL (1,639 characters), the control DIFFERS |
| US4 | the three standard axioms, nothing else, for the top theorem and the closed call | **HOLDS** | bf-1272, bf-1274 |
| US5 | the closed call green | **HOLDS** | bf-1274 EXIT=0 |
| US6 | at most 10 builds from the pin to the closed call, controls included | **HOLDS** | 3: bf-1272, bf-1273, bf-1274 |
| US7 | UX1 refuses [12, 16]; UX2 [0]; UX3 [3, 7, 8, 12] (the model's lists) | **HOLDS** | bf-1273 EXIT=0: each list proved equal to `refusedK`'s by the kernel |

7 of 7 hold. The first instance of StepsCheckK found no gap, the risk the price named.

## The route, in builds
Before the pin: the printer twice (bf-1270, bf-1271, row 1016). After it: the instance green at its first build (bf-1272, peak
footprint 0.73 GB by footprint_guard_all), the controls (bf-1273, 0.88 GB), the closed call (bf-1274, 0.23 GB). The price said 5
to 10 builds; 3 were used, because the claims model was checked against every printed path before the pin. A fourth, bf-1275,
rebuilt X86UjSteps.lean after the read's F1 changed its generated header (no declaration changed).

## Limits
- *2026-12-22: the same number on the whole safe domain, with the answer and the memory at that moment: `RESULTS-STEPS-P2-ANY.md`.*
- The bound is in Lf, the from capability's length, not in the bytes the loop reads before its k-th NUL; row 1012's Z measure is
  the route to a bound in those (not done here). *[12-21: done since, by a count of NULs: 19,271 + 19,187 Z, `unesc_x86j_steps_z`,
  RESULTS-STEPS-Z-PACKED.md.]*
- 19,187 is the worst price per advance of from's index (a backslash followed by a byte from 9 to 13). The model's 65 word-level
  runs at size 16, k 4 used at most 0.717 of the bound (0.641 at size 1000, k 1). Nothing is measured on the compiled machine code.
  *[12-21, row 1043: it is now; the largest share of this bound is 0.7630, RESULTS-S4-SUDO-STEPS.md.]*
- The claims model is a Python model of chkK; the kernel's acceptance of the claims (`uj_labels`) is what is relied on, and the
  model's control lists were checked against the kernel's (US7).
- The printer ran at two pairs of constants; `uj_labels` holds for every size and k.

## After the non-author read (reader-1017, a fresh session, no Lean run: HOLDS WITH CORRECTIONS, F1 to F11, all taken)
The read re-derived the 19 claims, the rate and the four raised boxes with its own model, checked the five build headers' hashes
against git, and re-ran the census, the claims model and both generators byte for byte.
- **F1 (MEDIUM), taken.** "Reaches its answer" said more than the theorem: it bounds the steps to the returned value, not to the
  bytes the loop writes into user_args (TotalUj.lean keeps "its answer" for value and memory). The generator's header now says
  "returns its value … says nothing of the bytes the loop writes into user_args"; X86UjSteps.lean regenerated from it (the controls
  file byte-identical) and rebuilt (bf-1275). Not edited: the pinned PREDICTIONS:10 (this line is its erratum) and the subject of
  commit 7b7417a0 (this line is its correction). The same phrase heads the step files of rows 992, 996, 1009, 1010 and 1012: queued
  as row 1019.
- **F2 (LOW), taken.** mk_uj_steps.py's premise comparison reads one string twice and cannot fail. probes/steps2/premises_same.py
  now has an `unesc` pair over the FILES: `unesc_x86j_reaches` 1,639 characters, `unesc_x86j_steps` 1,639, EQUAL; the control
  `dn_x86j_steps` DIFFERS; rc 0. On a copy of X86UjSteps.lean without `(hne : zs ≠ [])` it reads DIFFER, rc 1.
- **F3 (LOW), taken.** The claims model ran before the pin (its outputs 02:44, the pin 02:47), not after it as PRICE:56 put the
  steps. So US1, US3 and US7 predicted the kernel's agreement with a model that had already run; the generator and every build came
  after the pin.
- **F4 (LOW), erratum to PREDICTIONS:19-20.** Labels 9 and 16 advance the index on a path with no load; 13 and 15 need d ≥ 1 because
  they lead to 16 with no load, not because their own call advances it.
- **F5 (LOW), erratum to PREDICTIONS:42.** 0.717 is the largest RATIO (236,032 of 329,110, Lf 16); the largest total is 257,632.
- **F6 (LOW), taken.** PRICE-STEPS-UNESC.md:19: 8 of the 37 from-loads are at index -1 (the FAULT leaves); corrected there.
- **F7 (LOW), recorded.** `refusedK` names labels, not checks; the read derived from the code that UX1 and UX2 refuse at the call's
  fit and UX3 at D-CALL (labels 3, 7, 8) and at CHECK (label 12). No control here reaches chkLet's FAULT-leaf arm (`negIdx`, used 8
  times), its `ret` hand-on, D-STORE (not exercised at all: every store goes to user_args, whose length word is not the claim's),
  X-CALL (rx = 0) or startL's length place. So "StepsCheckK's first instance" exercised its let-blocks and FAULT leaves, not D-STORE.
- **F8 (NOTE).** No theorem here states `refusedK` of the real table is `[]`; it follows from `uj_labels` by definition. No red was
  run in this row; that `by_kernel` refuses a wrong list was shown in row 1012 (bf-1264).
- **F9 (NOTE), erratum to PREDICTIONS:29-30.** The 3 in 22,121 is `s3_refines_n`'s `m ≤ t + 3` (StepsRun.lean:312), the entry stub.
- **F10 (NOTE).** 24 of the 65 runs at (16, 4) and 11 at (1000, 1) end in a fault: inputs the theorem's premises exclude. The 0.717
  mixes them in; none is over the bound.
- **F11 (NOTE).** That 19,187 is the least rate for any table and every a least are the model's results; Lean shows UX1 and UX2.
  The read's own cycle check: the cycle 3 -> 4 -> 5 -> 6 -> 7 -> 8 -> 10 -> 12 -> 3 has price 19,187 and one advance, so no table
  pays it at 19,186.
