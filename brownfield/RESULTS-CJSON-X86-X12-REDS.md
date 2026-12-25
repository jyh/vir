# RESULTS-CJSON-X86-X12-REDS: each of the three changed statements is red at the step named, and both copies of the theorems are green (row 1053)

2026-12-24, the 375th vir head, local branch `row1053`. Predictions pinned at 802f605d (PREDICTIONS-CJSON-X86-X12-REDS) before the build. **Build 8 of at most 28: bf-1566, `saltbuild EXIT=1`, as a red file must.** The log's header names the file by the sha256 that the predictions give (`15cbc12c41acfdb9`).

| id | verdict | measured |
|---|---|---|
| R1 | **HOLDS** | `EXIT=1` |
| R2 | **HOLDS** | 3 error lines (`saltbuild COUNTS err=3`), all in the file: lines 60, 100 and 145. None at line 156 or behind it |
| R3 | **HOLDS** | 60 (A): `hHq` has `some (Int.ofNat ((CJM.region s out).getD i 0))`, the statement asks for `some (Int.ofNat ((s ++ [0]).getD i 0))`. 100 (B): `h` has `0#Width.w32.n` where the statement has `1#Width.w32.n`; nothing else differs in the two types that Lean prints. 145 (C): `hi` has `i < s.length + 2`, expected `?m.390 < s.length + 1` |
| R4 | **HOLDS**, and of the two columns named for line 60 it is the first | 60:55, 100:13, 145:53, each `Application type mismatch`. Lean fixed the cell's number from the statement before it read `hHq` |
| R5 | **HOLDS** | `out_D` and `value_E` on `[propext, Classical.choice, Quot.sound]`; `out_A`, `value_B` and `out_C` each on `[propext, sorryAx, Classical.choice, Quot.sound]` |
| R6 | **HOLDS** | 0 `Built` lines (the same count reads 2 in bf-1565, which built the two modules) |

The doubt that the predictions name did not come about: B's mismatch was reported without a timeout. The lean process of the file peaked at 0.18 GB of physical footprint (the guard's output for this build is not in the repository).

**Stages X1 and X2 took 2 builds of their 2 to 5** (bf-1565 green, bf-1566 the reds). Row 1053 stands at 8 of at most 28; the next stage is the total form.

## Limits
- **The changes are of the statement.** The term and the proof text are the theorem's. Each red shows that this proof text does not prove the changed statement; none shows that the changed statement is false, and none shows that another program fails the theorem.
- A's clause is true of a text that the SPEC leaves as it is. C's clause speaks of a cell behind json's region, and nothing here says what that cell holds at the done state.
- D and E show that the copying changes nothing but the name. They are not a second proof.
- **No closed store is shown to meet the premises of either theorem.** Green or red, a statement over premises that nothing is shown to meet says nothing of a run. The witness is a later stage. **Since builds 11 and 12 (bf-1569, bf-1570) there are two:** RESULTS-CJSON-X86-WIT-A and RESULTS-CJSON-X86-WIT-B.
- The generator's refusals were tried with three changed needles before the pin (two refused; the third, a needle that the theorem holds once, did not). Its check that exactly 2 lines differ has no changed copy of its own.
- Read by its author alone.
