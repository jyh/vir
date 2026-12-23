# RESULTS — STATUS-vir row 917: `--bool-not` in LAYER mode (PREDICTIONS-T-BOOLNOT-LAYER, pinned at 33e62995)

Scored 2026-12-08 by the 247th vir head on local branch `brownfield-layer`. Python + native only, 0 logs. **9 of 9 HOLD.** Under `--bool-not`, layer mode reads
`xor i1 A, true` as `not A`; every moved run is that one rewrite, in layer mode only; nothing moves with the flag absent; cJSON's
term agrees with native ASan as before (199,998 of 199,998), and its NEW against the x86 terms is two info keys, no construct.
Every output is in probes/boolnotlayer/ (CMD.txt names each command) and object-NEXT887/price917/. T_OLD is f9dc064b's T.

| id | verdict | measured |
|---|---|---|
| BL1 | **HOLDS** | t_unchanged.py T_OLD vs the new T: `files 104, runs 6656 (old: 3104 accepted, 3552 rejected), differ 0`, rc 0 (t_unchanged.out). tl_reprint with the rule, before the PRICED change: `TL-REPRINT 71/71 IDENTICAL`, rc 0 (tl_reprint_bl1.out). |
| BL2 | **HOLDS** | t_boolnot_layer.py T_OLD vs the new T, 125 files × 64 modes: off and voidret `same 8000`; boolnot `same 7936 · REWRITE-EXACT 64 · OTHER 0`, layer 64, non-layer 0: cjson_minify_v1710__S1 32, probes/int/bool_logic 32; both `same 7872 · REWRITE-EXACT 128 · OTHER 0`, layer 128: cjson_minify_v1710, the S1 stand-in, bool_logic and vn 32 each; `PASS`, rc 0 (t_boolnot_layer.out). |
| BL3 | **HOLDS** | t_voidnot_census.py (row 910's, unchanged) T_OLD vs the new T: off `same 8000`; voidret `REJ->ACC 64 · ACC MOVED 0` (cjson_minify_v1710 and vn, 32 each, layer); boolnot `same 7840 · REJ->ACC 32 · REJ->REJ' 64 · ACC MOVED 64` (the moved: S1 32 and bool_logic 32, all layer); both `same 7776 · REJ->ACC 160 · ACC MOVED 64`; `FAIL`, rc 1 by its row-910 rule, on exactly BL2's S1 and bool_logic runs (census910.out). |
| BL4 | **HOLDS** | A38 written, T unchanged (841534b8): `llvm2s1 selftest: 6 arms failed`, all six A38 (per layer mode: the prog is not the rewrite; info boolnot None), none in mode {} (selftest_red.out). With the rule, A37 unedited: `3 arms failed`, each `A37 … vn info voidret=1 boolnot=1`, one per layer mode (selftest_rule_a37old.out). A37's expectation moved to boolnot 1 in every mode: `0 arms failed` (selftest_green.out). A37's 484 interpreter runs against vn.native.txt passed at every stage with the new reading. |
| BL5 | **HOLDS** | mutants.out (a symlinked mirror; T in the tree never edited): **M-BN2** (binds A) 273 FAIL lines, A37 270 (vn's runs disagree with native in the three layer modes) and A38 3, none in mode {}; t_boolnot_layer rc 1, OTHER 64 under boolnot and 128 under both. **M-FL** (no flag test) 3 FAIL lines, each `A38 … flag absent: bool_xor(A, true) sites 0, not 1`; t_unchanged `differ 32`, the one file probes/int/bool_logic.O0.ll. **M-CNT** (count outside layer only) 6 FAIL lines, A37 3 and A38 3, the layer info checks. |
| BL6 | **HOLDS** | T `--layer --no-default --cap-var --movechk --poison-join --void-ret --bool-not --lean` on cjson_minify_v1710.O0.ll: ACCEPTED, 49 blocks; `cmp` 0 against TL_cjson_minify_mcvj.predicted.txt (67,076 B, sha256/12 26a975fdaac7), the file derived before the rule existed. Installed as Brownfield/TL_cjson_minify_mcvj.lean; PRICED `cjson_j` and its TL-REPRINT.tsv row gain `boolnot`; `TL-REPRINT 71/71 IDENTICAL`, rc 0 (tl_reprint_bl6.out). |
| BL7 | **HOLDS** | run_916.sh into object-NEXT887/price917/, rc 0. Equal to price916/: chain-logs, row916-mutants, back-edges-dn_v2_j, back-edges-cares_whole_j. weighted-cjson_j.out: 2 lines (`T:` gains `--bool-not`; CP1 `67076 B sha256/12=26a975fdaac7`), every block and SUMMARY line equal. back-edges-cjson_j.out: line 1 only. x86-census-cjson_j.out: the SUBJECT line and exactly the predicted feature rows (or/2 gone; and/2 28, not/1 7, bool 9, fst 855, snd 2906, var 1221; `info:boolnot 1 0 0/17 NEW`); `VERDICT: 2 NEW feature(s) ['info:boolnot', 'info:voidret']; 2 MORE feature(s) ['code:letOp:load', 'code:letOp:m.sext']`. |
| BL8 | **HOLDS** | cjson_minify_diff.py with the new T, `--ll` v1.7.10 `--kw voidret,boolnot`: `modes 18, runs 199998, agree 199998, differ 0`, rc 0; the output with its rc line is `cmp` 0 against diff911/v1710.out (diff_v1710.out). The 10 layer modes (8 D16, C, H) ran the new term; their agreement, PROBE counts included, is unchanged. |
| BL9 | **HOLDS** | PRICE-CJSON ADDENDUM 1 (this commit): the x86 S3 +2 withdrawn, 6–40; total 49–151 (L2 20–69 · x86 29–82); ≈ 83 and ≈ 119 unchanged; PC2 annotated. RESULTS-T-VOIDNOT gains the same dated note for its layer-mode sentences. |

## The rule, in T (tools/llvm2s1.py)
- In layer mode, under `--bool-not` (`boolnot=`), `%x = xor i1 A, true` (no flags, the literal `true` second) binds %x to L1's
  `not A`, before row 511's bool_xor. Any other i1 and/or/xor is row 511's reading; with the flag absent nothing moves (BL1).
- `info['boolnot']` counts the lines in layer mode too, named only when not 0 (row 910's rule).
- Not a deviation: `xor i1 A, true` and `not A` are the same boolean, and T's interpreter agrees with native on vn (A37) and on
  cJSON (BL8) under the new reading. It changes which L1 operators a term uses, not what it computes.

## What it changes downstream
- cJSON's hardened term carries no `.or`: its NEW against the 17 x86 terms is two info keys, T's readings, and no term construct.
  `.not` is carried by 16 of 17. PRICE-CJSON ADDENDUM 1 withdraws the S3 widening that the `or` alone justified.
- PC2 (PRICE-CJSON, "`--bool-not` reads no line in a layer term") and RESULTS-T-VOIDNOT's layer-mode sentences are true of T up to
  f9dc064b; each carries a dated note. The pinned PREDICTIONS pages are not edited.

## Also checked at this commit (not predicted)
- Recorded outputs unchanged, `cmp` 0 when regenerated: logs/cut-planner.out, logs/weighted-planner-price-cares_whole_j.out,
  object-MUSL/price-863-dn_m2_j.out. Selftests pass: llvm2s1 (0 failed), cut_planner, weighted_planner, back_edges 3/3,
  cjson_x86_census 6/6, chain_logs 4/4, tl_reprint 5/5.

## Disclosed
- One expectation in A37 moved after the pin, as BL4 named: boolnot `None if lay else 1` → `1` (selftest_rule_a37old.out is the
  red that moved it).
- The copies of the old sentence ("layer mode already reads it", "reads no line in a layer term") were found by `git grep -F`
  over brownfield/ (five needles): T's comments are replaced; RESULTS-T-VOIDNOT and PRICE-CJSON carry dated notes; the pinned
  PREDICTIONS-T-VOIDNOT and PREDICTIONS-PRICE-CJSON are not edited. probes/voidnot/vn.c's comment "(boolnot, outside layer
  mode)" is left as written: vn.O0.ll pins vn.c by its MD5 (DIFile checksum), so an edit would unpin the fixture.
- t_voidnot_census.py is unchanged: its rc 1 against the new T is its row-910 rule meeting this row's change (BL3), and
  t_boolnot_layer.py is the instrument of record for what the flag moves now.

## Limits
- REWRITE-EXACT is syntax: it shows each moved term is the one rewrite, not that the rewrite preserves meaning; that is read by
  T's interpreter against native (A37 on vn's 121 rows; BL8 on cJSON's 11,111 cases × 18 modes), not by L1/L2's Lean semantics.
- The 64 modes are t_unchanged's six flags; reach_887's REC and WIDE modes carry no boolnot and are untouched.
- Choosing cJSON as the next program is his (12-14).
