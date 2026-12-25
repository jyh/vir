# RESULTS — STATUS-vir row 722 cares_encode_fixed stage 2: statics, env and value transfer (PREDICTIONS-CARES-ENCODE-FIXED-STATICS, pinned 2c5c47c)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_encode_fixed_s2.py and
tools/open_census.py (2c5c47c, 14:58:40); StaticsFv, EnvFv, TransferFv and the red written by the tool, each cmp-equal to the
pre-pin dry run, committed before any build (6b760e2, 14:58:48); bf-438, then bf-439.

**All three files GREEN at the first build** (bf-438: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, no warning in any
Fv file; StaticsFv 3.0 s, EnvFv 0.97 s, TransferFv 11 s). `S2BE.fv_compile_noovf` (S2B for c-ares 1.12.0's writer, open only
`hsrc`) and `S2BS.fv_value_typed` / `fv_value_typed_tight` (every returning ⟶₂ run of the typed instance returns retC (enc s) as
`bits 32`, name unchanged and q0 holding (enc s).1) are on the three axioms.

| id | measured | verdict |
|---|---|---|
| FS1 | `fv_ok2` by `rfl`, [propext]. | **HOLDS** |
| FS2 | `fv_hT`, `fv_good`, `fv_hlen`, **`fv_link` by `rfl` with [cap name, cap q0]**, each [propext]. | **HOLDS** |
| FS3 | `fv_value_typed` from `FV.cares_fixed_cv_value` and `fv_value_typed_tight` from `FV.cares_fixed_cv_value_tight`, no new ⟶₂ lemma, TransferKv's proof text; both on the three axioms. | **HOLDS** |
| FS4 | `fv_compile_noovf` on the three axioms with `envRel_cap2` from EnvCv, unchanged. | **HOLDS** |
| FS5 | bf-439 (audit): `saltbuild EXIT=1`, **TWO errors, both on `fv_link`**: **:34:0** "Not a definitional equality" (the swapped `[cap q0, cap name]` side against `FV.eFv' q0 name`), **:36:95** "Type mismatch"; 0 elsewhere. | **HOLDS** |
| FS6 | 2 builds (≤ 3), `ticket P2` each, committed sources; every module under 12 s; `git diff --name-only --diff-filter=MDR 2c5c47c..HEAD -- '*.lean' brownfield/tools/` lists 0 files (the stage only added four). | **HOLDS** |

**6 of 6 HOLD.** The opened-name census (tools/open_census.py, run before the pin) passed TransferFv's six named opens and no build
contradicted it: no `Ambiguous` or unknown-identifier error. The red shows the two caps' ORDER is checked: a swap is refused by
`rfl`, so `[cap name, cap q0]` (name first) is the instance the L2 proofs are about.
Disclosed at the pin: a draft typed the derive pass's row count as 72 (the output's line count); the tool's count is 71, and the
pin says so. The census tool's first cut over-reported a name outside the file's import closure; fixed before the pin.

**Next: stage 3 (the source-range premise) for the writer.** Its block map (read at this head, `tools/block_map.py
object-CARES/cares_encode_fixed.O0.ll --layer --no-default --movechk --cap-var --all-ops`): `SUMMARY blocks=33 loads=23 stores=6
m=49 not_conditions=6`. Its pin reads the map block by block first; `srcR_mopW` (SrcRW) is available for any checked op on a
symbolic word. Then the re-price gate (PRICE-CARES-ITEM5-X86's order).
