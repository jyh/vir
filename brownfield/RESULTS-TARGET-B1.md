# STATUS-vir row 521, step 1: the kernel evaluates u32_add's code-size premises — scored (PREDICTIONS-TARGET-B1 TC1–TC3)

Scored 2026-12-01 by the 113th vir head on local branch `brownfield-layer`. The predictions (65b6bbc) were committed before the
probe (a4a088f). The writer is also the builder. **A non-author read is OWED.**

| id | measured (bf-062, attempts/HbProbe.lean: a = 5, ilen 15, base 0x400000) | verdict |
|---|---|---|
| TC1 | `saltbuild EXIT=1` with exactly 1 error, counted in both orders: HbProbe.lean:21:67, where `decide` proved `S3.bytes CU (S3.allCode CU tblU mainU) < 16` FALSE. `hb_green` (`< 2 ^ 64`) closed in the same build, `[propext]`. | **HOLDS** |
| TC2 | `#reduce` printed `1` (the table's length), `5` (`S3.needW mainU`) and `1274` (the byte count). needW 5 ≤ 16. | **HOLDS** |
| TC3 | 1 bf build, 9.9 s from start to end. | **HOLDS** (1 ≤ 2) |

## What it settles
PRICE-TARGET-SIDE's one unmeasured line, the kernel evaluation of `hb`/`hNm`/`hNt` on a concrete program, is measured. It is cheap
(seconds), with no deep-recursion wall. The S2 table has 1 entry, main needs 5 buffer words, and the code is 1,274 bytes at ilen 15.
The router's `F_need` also gives 5. The price's remaining lines (a concrete `Lay3` for `hL`, `hcanon`, `ilen`) carry no measured
risk.

## What this does NOT claim
It is one argument (a = 5). For every a, `hb` needs either a proof that the size does not depend on a (the immediates are words of
a fixed size at ilen 15), or an `rfl` at a free a, as `eU_table` was. Nothing is discharged in `u32_add_x86_proved` yet.
