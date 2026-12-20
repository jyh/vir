# RESULTS-STEPS-UNESC: how soon sudo's compiled fixed unescape loop returns (STATUS-vir row 1017)

Scored 2026-12-20 by the 307th vir head against PREDICTIONS-STEPS-UNESC.md, pinned at 9437580e (02:47:00 -0800) before any line of
the generator or the instance. The order: the pin commit holds the claims model (probes/steps2/unesc_claims.py, written by an
executor from the row's brief) and its two outputs, and no generator, instance or controls file; mk_uj_steps.py was written after
it. Every build below is judged by its `saltbuild EXIT` line.

**In one line.** On exactly the premises of `unesc_x86j_reaches` (TotalUj.lean; compared as text by mk_uj_steps.py, with
`dn_x86j_value_reaches` as the control that must differ), sudo 1.9.5p2's fixed unescape loop, compiled with size and k as
constants of the program, reaches within **22,121 + 19,187 · Lf** steps of the x86 model a state that holds the value it returns,
Lf the from capability's length (`unesc_x86j_steps`, Brownfield/S2B/X86UjSteps.lean:71, bf-1272). It says nothing of the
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
to 10 builds; 3 were used, because the claims model was checked against every printed path before the pin.

## Limits
- The bound is in Lf, the from capability's length, not in the bytes the loop reads before its k-th NUL; row 1012's Z measure is
  the route to a bound in those (not done here).
- 19,187 is the worst price per advance of from's index (a backslash followed by a byte from 9 to 13). The model's 65 word-level
  runs at size 16, k 4 used at most 0.717 of the bound (0.641 at size 1000, k 1). Nothing is measured on the compiled machine code.
- The claims model is a Python model of chkK; the kernel's acceptance of the claims (`uj_labels`) is what is relied on, and the
  model's control lists were checked against the kernel's (US7).
- The printer ran at two pairs of constants; `uj_labels` holds for every size and k.
