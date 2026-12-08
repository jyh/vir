# PREDICTIONS — STATUS-vir row 910: T's two opt-in rules for cJSON_Minify's MECHANICAL refusals, `--void-ret` and `--bool-not`

Pinned 2026-12-08 by the 245th vir head on local branch `brownfield-layer`, BEFORE any selftest arm, any census run or any change
to tools/llvm2s1.py (T at effdffcc). The fixture probes/voidnot/ (vn.c, vn_native.c, run_native_vn.py, vn.O0.ll, vn.native.txt:
121 rows) was built before this page and is committed with the red arm; nothing here was measured on it with T.
Why: row 887's next-program survey (its kit is object-NEXT887/) ranks cJSON_Minify v1.7.10 first, ACCEPTED in every mode only
with two hand STAND-INS (void → int; `!` → `== 0`), and says "the two T rules themselves are not written yet". The choice of the next
program is his (12-14); both rules are general C (a void function; `!` used as a value), so they serve any choice.

## The change (the object): two opt-in flags, each off by default (every other output unchanged, row 733)
- **voidret `voidret=True`, CLI `--void-ret`.** `ret void` is read as `ret i32 0`: the S1 stand-in's reading, taken by T instead
  of by an edit of the source. DECLARED DEVIATION, named wherever a result is cited: a void function's term returns 0 (`bits 32 0`
  in layer mode, `int 0` otherwise), a value the C caller never sees. `info['voidret']` counts the lines so read, present only then.
- **boolnot `boolnot=True`, CLI `--bool-not`.** Outside layer mode, `%x = xor i1 A, true` (clang -O0's form of a C `!` whose value
  is used, e.g. an operand of `&&`) binds %x to L1's `not A`. Only that form: any other `xor i1` stays refused outside layer mode.
  In layer mode nothing changes (row 511 already reads every i1 and/or/xor). `info['boolnot']` counts the lines, present only then.

## Instruments
- tools/t_unchanged.py OLD NEW (its own population: object*/*.ll + probes/*/*.ll, 64 modes; flags off).
- tools/t_voidnot_census.py OLD NEW (new, committed with the red arm): every .ll under brownfield/ outside .lake, found by `find`
  (124 before this row's fixture; 125 with vn.O0.ll), × t_unchanged's 64 modes, NEW under four configs (off · voidret · boolnot ·
  both) against OLD with no flag. Each run is SAME, REJ→ACC, REJ→REJ′ (another message) or ACC MOVED. It prints the counts per
  config and each differing file with its counts, and exits 1 if config `off` differs anywhere or any config moves an ACC.
- object-NEXT887/reach_887.py's 28 modes for cJSON (D16 · REC · WIDE), run with both flags added to each mode by a scratch driver.

## Predictions (each scored HOLDS / FALSE in RESULTS-T-VOIDNOT, never edited here)
VN1  Flags off: t_unchanged.py effdffcc's T vs the new T: differ 0, rc 0. t_voidnot_census `off`: 0 differ over 125 × 64 = 8,000.
VN2  No config moves an ACC outcome: ACC MOVED = 0 under voidret, boolnot and both (the census's rc 0).
VN3  Under voidret alone, every differing run is in a file carrying `ret void` (cjson_minify_v1710, cjson_minify_v1711,
     probes/temporal/store_local_addr, probes/voidnot/vn), and in NO non-layer mode of cjson_minify_v1710 or vn (their `xor i1`
     block comes before their return block, so it stays the first refusal). cjson_minify_v1711: 0 differ ("need exactly one define").
VN4  Under boolnot alone, every differing run is in a NON-LAYER mode (layer=False) and in a file carrying `xor i1 _, true`
     (cjson_minify_v1710, cjson_minify_v1710__S1, probes/int/bool_logic, probes/voidnot/vn).
VN5  Under both, cjson_minify_v1710.O0.ll (no stand-in) is ACCEPTED in reach_887's 28 modes: D16 16/16, REC 10/10, WIDE 2/2, as the
     S2 stand-in is (reach-standins.out).
VN6  vn without the flags: refused in A37's non-layer mode ({}) with `outside the first subset: %lnot = xor i1 %13, true` and in
     its three layer modes with `outside the first subset: ret void`. With voidret alone, the layer modes ACCEPT; with boolnot alone,
     mode {} is refused with `outside the first subset: ret void`.
VN7  With both, vn is ACCEPTED in A37's four modes (tools/llvm2s1.py's modes_dr), and in each its term, run by T's interp on a heap
     of the case's bytes and a final 0, ends `done` with return 0 and the heap equal to vn.native.txt's bytes on 121 of 121.
VN8  Selftest: with A37 written and T unchanged, the selftest fails, and every FAIL line names A37 (the arm calls translate with
     the new keywords: a TypeError, caught as "A37 raised"). With the rules: `llvm2s1 selftest: 0 arms failed`.
VN9  Mutants, each restored by cmp before the next: (M-RV1) voidret returns 1 in place of 0: the selftest reds, every FAIL line
     names A37. (M-BN) boolnot binds `A` in place of `not A`: the selftest reds, every FAIL line names A37 and its mode {} only.

## What would show this page wrong
A FALSE above; a census population other than `find`'s; an ACC moved by either flag; A37 green before the rules exist; a mutant
that A37 does not red.
