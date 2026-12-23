# RESULTS — STATUS-vir row 722 cares_count stage 2: statics, env and value transfer (PREDICTIONS-CARES-COUNT-STATICS, pinned 95c459e)

Scored by the 169th vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_count_s2.py (95c459e,
14:11:52); StaticsKv, EnvKv, TransferKv and the red written by the tool, each cmp-equal to the pre-pin dry run, committed before
any build (816de96, 14:11:57); bf-427, then bf-428.

**All three files GREEN at the first build** (bf-427: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; StaticsKv 1.1 s,
EnvKv 0.97 s, TransferKv 1.8 s). `S2BE.kv_compile_noovf` (S2B for cares_count, open only `hsrc`) and `S2BS.kv_value_typed` (every
returning ⟶₂ run of the typed instance returns cntK as `bits 32`, the region unchanged) are on the three axioms.

| id | measured | verdict |
|---|---|---|
| KS1 | `kv_ok2` by `rfl`, [propext]. | **HOLDS** |
| KS2 | `kv_hT`, `kv_good`, `kv_hlen`, **`kv_link` by `rfl` with [cap name]**, each [propext]. | **HOLDS** |
| KS3 | `kv_value_typed` from `KV.cares_count_cv_value`, no new ⟶₂ lemma, on the three axioms. | **HOLDS** |
| KS4 | `kv_compile_noovf` on the three axioms with `envRel_cap1` from EnvAv, unchanged. | **HOLDS** |
| KS5 | bf-428: `saltbuild EXIT=1`, **TWO errors, both on `kv_link`**: **:34:0** "Not a definitional equality", **:36:80** "Type mismatch"; 0 elsewhere. | **HOLDS** |
| KS6 | 2 builds (≤ 3), `ticket P2` each, committed sources; every module under 2 s; `git diff --name-only --diff-filter=MDR 95c459e..HEAD -- '*.lean' tools/` lists 0 files. | **HOLDS** |

**6 of 6 HOLD.** One linter warning, StaticsKv :29:21 (`<;>`), is kv_good's carried text (StaticsZv :29:21, StaticsAv :47:21).
Disclosed at the pin: the tool's first derive run found 2 wrong counts and 3 residues, all fixed from the measurement before the pin.

**Next: stage 3 (the source-range premise) for cares_count.** Its block map (read at this head): 11 blocks, 7 loads, 0 stores, 4
negated tests, a moving Int offset p (movechk guards in blocks 4 and 6), and TWO checked i32 adds (`chk addNsw .w32`, blocks 5 and
9) of len. A checked add with a symbolic len does not step by `rfl`, so the design (to be pinned): len = ofNat 32 c with the
invariant c ≤ p + 1, the source's own `add1_32` move at each add, and a region bound **Ln ≤ 2³⁰** (not 2⁶⁰: len is an i32), which
stage 4 then carries as a hypothesis.
