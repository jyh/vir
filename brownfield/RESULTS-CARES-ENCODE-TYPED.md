# RESULTS — STATUS-vir row 722 cares_encode stage 1: the 1.11.0 writer's typed derivation (PREDICTIONS-CARES-ENCODE-TYPED, pinned 4ad66f1)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_encode_typed.py (4ad66f1,
15:29:54); TypedEv written by the tool, cmp-equal to the pre-pin dry run, committed before any build (0fb3b2c, 15:29:54); bf-447.

**GREEN at the first build** (bf-447: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, no warning in TypedEv; 2.7 s).

| id | measured | verdict |
|---|---|---|
| WT1 | `lift_tyW` by `rfl`, [propext]. | **HOLDS** |
| WT2 | `git diff --name-only --diff-filter=MDR 4ad66f1..HEAD -- '*.lean' brownfield/tools/` lists 0 files (TypedS, TypedCv, TypedFv untouched). | **HOLDS** |
| WT3 | `wv_typedB : HasTypeB Γw [true, true] eTyW wvTr`, [propext]: the 23 loads, 6 stores, len's `bits 32` slot and the return pass. | **HOLDS** |
| WT4 | `ctlW_untyped`, `ctlW_pair`, `ctlW_nostore` (crc32's store-refusing checker: `false`), each [propext]. | **HOLDS** |
| WT5 | `ownW_untracked`, [propext]. | **HOLDS** |
| WT6 | `wv_wfB`, `wv_fnOk`, each [propext]. | **HOLDS** |
| WT7 | The text is the generator's (cmp-equal to the dry run whose counts were pinned: 3 / 4 / 1 / 8). | **HOLDS** |
| WT8 | 73 lines; 1 build, `ticket P2`; 2.7 s; every printed declaration on [propext]. | **HOLDS** |

**8 of 8 HOLD.** Disclosed at the pin: three replacement counts carried over from the 1.12.0 tool were wrong at the first derive
run and were corrected from the measurement before the pin.

**Next: stage 2** (StaticsEv / EnvEv / TransferEv), from this row's Fv files: the same two caps and shape. The values differ in
their hypotheses: `cares_p1_cv_value` takes `hlab : labsLt (2 ^ 31) (bsR name fn z 0)` and the room `z + 2 ≤ Lq` (no `hz64`);
`cares_p1_cv_value_tight` takes hlab and the tight room.
