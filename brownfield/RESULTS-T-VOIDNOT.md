# RESULTS — STATUS-vir row 910: T's two opt-in rules for cJSON_Minify's MECHANICAL refusals (PREDICTIONS-T-VOIDNOT, pinned at c6310e32)

Scored 2026-12-08 by the 245th vir head on local branch `brownfield-layer`. Python + native only, 0 logs. **8 HOLD; VN2 FALSE at
its first run, then HOLDS after a disclosed fix**: the first implementation named `info['voidret']` / `info['boolnot']` (value 0)
whenever a flag was SET, so under either flag all 3,264 accepted runs of the census "moved", by that key alone (prog, table and
Lean text equal, checked directly on adler32_z and sum_copy). The page said the keys are present only when a rule reads a line; T now
does that, and the census reads 0 moved.
**cJSON_Minify v1.7.10 is through T with NO stand-in** (`--void-ret --bool-not`), in every mode row 887's survey ran: D16 16/16,
REC 10/10, WIDE 2/2, and in all 64 of the census's modes. Row 911 runs its term against the native table.

| id | verdict | measured |
|---|---|---|
| VN1 | **HOLDS** | tools/t_unchanged.py, effdffcc's T vs the new T, flags off: `files 104, runs 6656 (old: 3104 accepted, 3552 rejected), differ 0`, rc 0 (104 = its 103 + vn.O0.ll). tools/t_voidnot_census.py config `off`: `same 8000`, 0 files differing, over `125 .ll files (find, outside .lake) x 64 modes` (probes/voidnot/t_unchanged.out, census_after.out). |
| VN2 | **FALSE at the first run; HOLDS after the fix** | First run (census_run1.out): `ACC MOVED 3264` under voidret, boolnot and both, in 65 files per config (every accepted file: 63 carry neither form; the S1 stand-in and probes/int/bool_logic carry the xor form, moved in their layer-mode runs), census rc 1. Cause, read on a second axis (a direct compare): prog, table and Lean text equal; info gained `{'voidret': 0}` or `{'boolnot': 0}`. Fix: each key named only when its count is not 0 (T's comment records it); A37's layer-mode expectation for boolnot moved from 0 to absent. After (census_after.out): `ACC MOVED 0` in every config; `t_voidnot_census: PASS`, rc 0. |
| VN3 | **HOLDS** | voidret alone: `same 7936 · REJ->ACC 64 · REJ->REJ' 0 · ACC MOVED 0`, 2 files: cjson_minify_v1710 and vn, 32 each, all in layer modes (non-layer 0). cjson_minify_v1711 and probes/temporal/store_local_addr: 0 differ (their first refusals are elsewhere). |
| VN4 | **HOLDS** | boolnot alone: `same 7904 · REJ->ACC 32 · REJ->REJ' 64 · ACC MOVED 0`, 3 files, every differing run non-layer: cjson_minify_v1710 REJ→REJ′ 32 (now refused at `ret void`), the S1 stand-in REJ→ACC 32, vn REJ→REJ′ 32. probes/int/bool_logic: 0 differ. Both flags: REJ→ACC 160 (cjson_minify_v1710 64, vn 64, S1 32). |
| VN5 | **HOLDS** | reach_887's 28 modes with `voidret=True, boolnot=True` added in its run() (a scratch copy; `diff` shows the one changed line): cjson_minify_v1710.O0.ll **D16 16/16 · REC 10/10 · WIDE 2/2**; vn.O0.ll the same; the S2 stand-in 16/16 · 10/10 · 2/2 as before (it carries neither form) (reach_both.out). CLI: with `--void-ret --bool-not` ACCEPTED, `fn=cJSON_Minify blocks=49`; with neither, `REJECTED … outside the first subset: %lnot = xor i1 %36, true` (row 887's reason). |
| VN6 | **HOLDS** | A37: without the flags vn is refused in mode {} with exactly `outside the first subset: %lnot = xor i1 %13, true` and in the three layer modes with exactly `outside the first subset: ret void`; voidret alone ACCEPTS in the layer modes; boolnot alone in {} is refused with exactly `outside the first subset: ret void`. |
| VN7 | **HOLDS** | A37 with both flags in modes_dr's four modes: ACCEPTED, `info['voidret'] == 1`; `info['boolnot'] == 1` in {} and absent in the layer modes (after VN2's fix); T's interp on each of vn.native.txt's 121 rows ends `done`, returns 0, and leaves the native bytes in every cell: 484 of 484. |
| VN8 | **HOLDS** | With A37 written and T unchanged (4c9c143a): `llvm2s1 selftest: 1 arms failed`, `FAIL A37 raised TypeError("translate() got an unexpected keyword argument 'boolnot'")` (selftest_red.out). With the rules: `llvm2s1 selftest: 0 arms failed` (selftest_green.out). |
| VN9 | **HOLDS** | mutants.out: **M-RV1** (`ret i32 1`) 484 FAIL lines, 484 naming A37, all four modes (each run returns `('int', 1)`); **M-BN** (boolnot binds A) 90 FAIL lines, 90 naming A37, mode {} only (layer mode never reaches the rule). T restored and checked by cmp after each. |

## The rules, in T (tools/llvm2s1.py)
- `--void-ret` (`voidret=`): after parsing, each `ret void` line is read as `ret i32 0`, so the existing `ret` rules emit
  `ret (int 0)` (`ret (bits 32 0)` in layer mode) and pop the frame as before. **DECLARED DEVIATION, cited with any result on a
  voidret term:** the term returns 0, a value the C caller never sees.
- `--bool-not` (`boolnot=`): outside layer mode, `%x = xor i1 A, true` binds %x to L1's `not A`; any other `xor i1` is still
  refused there. Layer mode reads every i1 and/or/xor already (row 511), so the flag changes nothing in it.
- `info['voidret']`, `info['boolnot']`: the number of source lines each rule read, named only when it is not 0.

## Disclosed
- VN2's fix is a post-pin edit to T (the info keys) and to A37 (one expectation: boolnot absent, not 0, in layer mode). Nothing else
  in A37 or the census moved between the two runs.
- The fixture's first draft put `!` only in `if` tests, where clang -O0 folds it into the branch: its IR had no `xor`. It was
  rewritten (the `!` an operand of `&&` in a loop test, cJSON's form) before any T run on it (probes/voidnot/CMD.txt).

## Limits
- Agreement on vn (121 strings over 'a' 'b' 'c', length 0-4) is T's reference interpreter against native ASan, not L1/L2's Lean
  semantics. cJSON's agreement is row 911's.
- The census's 64 modes are t_unchanged's six flags; the rules' other interactions are read by reach_887's REC and WIDE modes.
- Choosing cJSON as the next program is his (12-14): these rules are general C and choose nothing.

## NOTE (2026-12-08, row 917)
The layer-mode sentences above ("Layer mode reads every i1 and/or/xor already … the flag changes nothing in it"; VN7's
`info['boolnot']` "absent in the layer modes") are true of T up to f9dc064b. Since row 917 (PREDICTIONS-T-BOOLNOT-LAYER,
RESULTS-T-BOOLNOT-LAYER) `--bool-not` reads `xor i1 A, true` as `not A` in layer mode too and names `info['boolnot']` there;
A37's one layer-mode expectation moved with it, and this page's census (t_voidnot_census) reds against the new T by its own
rule on exactly the 64 layer runs row 917 moves.
