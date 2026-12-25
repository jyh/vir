# PREDICTIONS — STATUS-vir row 917: `--bool-not` in LAYER mode (T only, no Lean)

Pinned 2026-12-08 by the 247th vir head on local branch `brownfield-layer`, BEFORE any selftest arm, any new tool or any change to
tools/llvm2s1.py (T at f9dc064b). Two inputs were measured on f9dc064b's T first and are committed with this page:
probes/boolnotlayer/baseline.out (baseline.py: the outcomes of the four .ll files carrying `xor i1 _, true`, per t_unchanged mode)
and probes/boolnotlayer/predict_tl.out (predict_tl.py: the predicted cJSON TL file, DERIVED from the stored one by the one rewrite
claimed below; TL_cjson_minify_mcvj.predicted.txt).
Why: row 916 (PRICE-CJSON §1) found cJSON's one NEW construct through x86 is `opd:prim:or/2`, row 511's layer reading of the `/*`
loop's `!` (`%lnot = xor i1 %36, true`) as `or[and[A, not true], and[not A, true]]`, and widened x86 S3 by +2 for it.

## The change (the object)
- **boolnot in LAYER mode.** Under `--bool-not` (`boolnot=True`), layer mode reads `%x = xor i1 A, true` (no flags, the literal
  `true` second) as L1's `not A`, before row 511's bool_xor. Every other i1 and/or/xor in layer mode is read as before; with the
  flag absent nothing changes. `info['boolnot']` counts the lines in layer mode too (named only when not 0, as row 910 set).
- **cJSON's PRICED entry `cjson_j` gains `boolnot`**; Brownfield/TL_cjson_minify_mcvj.lean is regenerated and its TL-REPRINT.tsv
  row gains `boolnot`. EXTRA and PROGRAMS do not change.
- **tools/t_boolnot_layer.py OLD NEW** (new): the census's population (every .ll under brownfield/ outside .lake, `find`) × t_unchanged's
  64 modes × the four configs (off · voidret · boolnot · both), OLD and NEW under the SAME config. A run is SAME, or REWRITE-EXACT
  (both accepted; NEW's prog equals OLD's prog with every bool_xor(A, true) replaced by `not A`, at least one replaced; NEW's info
  equals OLD's plus `boolnot`; table equal; NEW's Lean text equals lean_file of the rewritten prog), or OTHER. rc 1 on any OTHER, on
  any differing run in a non-layer mode or under a config without boolnot.

## Predictions (each scored HOLDS / FALSE in RESULTS-T-BOOLNOT-LAYER, never edited here)
BL1  Flag absent: tools/t_unchanged.py f9dc064b's T vs the new T: differ 0, rc 0. tools/tl_reprint.py, with PRICED and the TL
     file not yet changed: 71/71 IDENTICAL, rc 0.
BL2  t_boolnot_layer, f9dc064b's T vs the new T, over 125 files × 64 modes: off and voidret 0 differ. boolnot: 64 REWRITE-EXACT,
     all in layer modes: cjson_minify_v1710__S1 32 and probes/int/bool_logic 32 (cjson_minify_v1710 and vn stay refused at
     `ret void` in layer mode, the same message). both: 128 REWRITE-EXACT, layer only, 32 in each of the four files. OTHER 0,
     non-layer 0, rc 0.
BL3  The row-910 census (tools/t_voidnot_census.py, unchanged), f9dc064b's T vs the new T: off same 8,000; voidret as VN3
     (REJ->ACC 64, ACC MOVED 0); boolnot REJ->ACC 32 · REJ->REJ' 64 · ACC MOVED 64; both REJ->ACC 160 · ACC MOVED 64; rc 1 by its
     row-910 rule ("an ACC moved"), which held only while layer mode ignored the flag. The 64 moved are BL2's S1 and bool_logic runs.
BL4  Selftest, red first: A38 written (vn.O0.ll in modes_dr's three layer modes: under both flags the prog is the rewrite of the
     prog under voidret alone, with one site; info boolnot 1; a variant `xor i1 %13, false` is read as before with no boolnot key;
     the flag absent leaves bool_xor) and T unchanged: the selftest fails, every FAIL line names A38, none names mode {}. With the
     rule and A37 unedited: every FAIL line names A37's info check, one per layer mode (3). With A37's one expectation moved
     (boolnot 1 in every mode): `llvm2s1 selftest: 0 arms failed`.
BL5  Mutants, each restored by cmp: (M-BN2) the layer rule binds A in place of `not A`: the selftest reds, every FAIL line names
     A37 or A38, A38 among them, none names mode {}; t_boolnot_layer rc 1 with OTHER > 0. (M-FL) the rule fires without the flag:
     A38's flag-absent check reds in the 3 layer modes; t_unchanged differ 32 (bool_logic's layer modes; S1 and cJSON lie outside
     its glob). (M-CNT) the count kept outside layer mode only: A37's and A38's layer info checks red, 3 modes each.
BL6  The PRICED change: T --lean for cjson_j (`--layer --no-default --cap-var --movechk --poison-join --void-ret --bool-not`) is
     byte-identical to probes/boolnotlayer/TL_cjson_minify_mcvj.predicted.txt (67,076 B, sha256/12 26a975fdaac7); tl_reprint
     71/71 IDENTICAL, rc 0.
BL7  `run_916.sh` into object-NEXT887/price917/, then `diff` against price916/ file by file: weighted-cjson_j.out differs in
     exactly 2 lines (`T:` gains ` --bool-not`; CP1 67076 B, 26a975fdaac7), every block and SUMMARY line equal (b26 land.end59,
     the xor's block, is priced as a plain jump, 12,451, as b1); back-edges-cjson_j.out in line 1 only; x86-census-cjson_j.out in
     the SUBJECT line and the feature rows only: `opd:prim:or/2` gone, `opd:prim:and/2` 30 → 28, `opd:prim:not/1` 8 → 7,
     `opd:bool` 11 → 9, `opd:fst` 856 → 855, `opd:snd` 2911 → 2906, `opd:var` 1222 → 1221, a new row `info:boolnot` 1, 0, 0/17,
     NEW; VERDICT `2 NEW feature(s) ['info:boolnot', 'info:voidret']`, MORE unchanged. The other four outputs equal. rc 0.
BL8  tools/cjson_minify_diff.py `--ll object-NEXT887/obj/cjson_minify_v1710.O0.ll --kw voidret,boolnot` with the new T: output
     byte-identical to object-NEXT887/diff911/v1710.out (18 modes, 199,998 of 199,998 agree): the 10 layer modes' terms change
     and their agreement does not.
BL9  PRICE-CJSON gains a dated ADDENDUM: with BL7, NEW holds no term construct (two info keys: T's readings), so the x86 S3
     widening is WITHDRAWN: x86 S3 6–40, total **49–151** (L2 20–69 · x86 29–82); the two readings beyond the rule are unchanged
     (≈ 83, ≈ 119: blocks and WALKED equal by BL7). PC2's "reads no line in a layer term" is annotated as true of f9dc064b's T.

## What would show this page wrong
A FALSE above; a run moved in a non-layer mode, or with the flag absent; a moved run that is not the one rewrite; an agreement
change in BL8; a TL file other than the derived one; A38 green before the rule exists; a mutant that no arm reds.
