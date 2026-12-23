# RESULTS — STATUS-vir row 600 stage 2: m2's statics, env and link (PREDICTIONS-M2-STATICS, pinned ea65789)

Scored by the 135th vir head on local branch `brownfield-layer`. StaticsMv, EnvMv, TransferMv and the red (tools/mk_m2_statics_red.py
→ attempts/StaticsMvMutL.lean) were committed at afe75a1, before any build. bf-326 (targets EnvMv and TransferMv) then bf-327 (the red).

**GREEN at the first build** (bf-326: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; StaticsMv 3.4 s, EnvMv 1.1 s,
TransferMv 5.5 s). `Brownfield.S2BE.mv_compile_noovf` is on `[propext, Classical.choice, Quot.sound]`; every StaticsMv and
TransferMv theorem is on `[propext]`.

| id | measured | verdict |
|---|---|---|
| MS1 | `mv_ok2`, `mv_hT`, `mv_good`, `mv_hlen` and `mv_link` green; `ctlM_ok2_big` false by `rfl`. `mv_ok2`'s `show` has ONE `inRange` conjunct, and it matched Tm.ok2's unfolding at one letOp. | **HOLDS** |
| MS2 | `mv_compile_noovf`: ONE application of `VIRC.B.compile_refines_noovf`, D6's argument list less `k`'s (`mv_ok2 size hsz`), `envRel_cap2 hf hu`, `loader_ok`; on the three axioms. | **HOLDS** |
| MS3 | `mv_lowerT_link`, `mv_frag_typed`, `mv_frag_eMv'` by `rfl`, on `[propext]`. | **HOLDS** |
| MS4 | Green at build 1 of ≤ 2, `ticket P2`, on committed sources. | **HOLDS** |
| MS5 | bf-327 (mv_link's caps reversed): `saltbuild EXIT=1`, **2 errors, both mv_link's**: `:52:0` "Not a definitional equality" (reported at the declaration's `set_option … in` line) and `:54:103` "Type mismatch … rfl". Counted in both orders (2 and 2); no other declaration errs. | **HOLDS** |
| MS6 | **StaticsMv 63 lines, over its 60** (EnvMv 31 ≤ 35, TransferMv 28 ≤ 35, by `wc -l`). 0 edits to existing files (`git diff --name-status --diff-filter=MDR ea65789` to this commit: none). | **PART FALSE** (StaticsMv's line count) |

## Reading
- m2's typed instance compiles by S1∘S2 against the scaled loader, with `SrcInRange` the one open premise (stage 3). The link to
  the L2 proof's `eMv'` is by `rfl`, so stage 4's `mv_noFaultP` can take `unesc_m2_cv_safe` across it, as D6's did.
- **Builds so far for m2's chain:** stage 0a 1, stage 0b 1 + 1 red, stage 1 1, stage 2 1 + 1 red: 6 runs, 4 greens each at the
  first build.
- **Next (stage 3):** SrcMv, `SrcInRange` over m2's typed instance. D6's SrcUv is 269 lines; measure m2's blocks (tools/block_map.py)
  before the pin.
