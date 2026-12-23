# RESULTS — STATUS-vir row 722 cares_encode stage 2: statics, env and value transfer (PREDICTIONS-CARES-ENCODE-STATICS, pinned a3b9197)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_encode_s2.py (a3b9197,
15:31:59); StaticsEv, EnvEv, TransferEv and the red written by the tool, each cmp-equal to the pre-pin dry run, committed before
any build (a826a8b, 15:31:59); bf-448, then bf-449.

**All three files GREEN at the first build** (bf-448: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, no warning in an Ev
file; StaticsEv 2.8 s, EnvEv 0.89 s, TransferEv 11 s). `S2BE.wv_compile_noovf` (S2B for c-ares 1.11.0's VULNERABLE writer, open
only `hsrc`) and `S2BS.wv_value_typed` / `wv_value_typed_tight` (every returning ⟶₂ run of the typed instance returns retC
(enc s) as `bits 32`, name unchanged and q0 holding (enc s).1, under `hlab`) are on the three axioms.

| id | measured | verdict |
|---|---|---|
| WS1 | `wv_ok2` by `rfl`, [propext]. | **HOLDS** |
| WS2 | `wv_hT`, `wv_good`, `wv_hlen`, **`wv_link` by `rfl` with [cap name, cap q0]**, each [propext]. | **HOLDS** |
| WS3 | `wv_value_typed` from `EV.cares_p1_cv_value` and `wv_value_typed_tight` from `EV.cares_p1_cv_value_tight`, no new ⟶₂ lemma, TransferFv's proof text; both on the three axioms. | **HOLDS** |
| WS4 | `wv_compile_noovf` on the three axioms with `envRel_cap2` from EnvCv, unchanged. | **HOLDS** |
| WS5 | bf-449 (audit): `saltbuild EXIT=1`, **TWO errors, both on `wv_link`**: **:34:0** "Not a definitional equality", **:36:95** "Type mismatch"; 0 elsewhere. | **HOLDS** |
| WS6 | 2 builds (≤ 3), `ticket P2` each, committed sources; every module under 12 s; `git diff --name-only --diff-filter=MDR a3b9197..HEAD -- '*.lean' brownfield/tools/` lists 0 files. | **HOLDS** |

**6 of 6 HOLD.** Disclosed at the pin: the derive pass's first run found five of my typed counts wrong and one false residue,
fixed in the tool from the measurement before the pin.

**Next: stage 3** (SrcEv / SrcTypedEv) from SrcFv: the same blocks, loops and invariants; block 14's checked `len++` by SrcRW's
`srcR_mopW` (cares_count's k5R shape).
