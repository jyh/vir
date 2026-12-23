# RESULTS — STATUS-vir row 722 cares_encode_fixed stage 1: the writer's TypingB derivation (PREDICTIONS-CARES-ENCODE-FIXED-TYPED, pinned a84105c)

Scored by the 170th vir head on local branch `brownfield-layer`. The order: the pin with its tool (a84105c, 14:45:32); TypedFv
written by the tool, cmp-equal to the pre-pin dry run, committed before any build (88c567d, 14:45:38); bf-437.

**TypedFv is GREEN at the first build** (bf-437: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, no warning; 3.0 s).
`S2BS.fv_typedB : HasTypeB Γe [true, true] eTyE fvTr` holds for c-ares 1.12.0's writer's two-cap term, its 23 loads and six
stores included, by TypedS's checker reused unchanged.

| id | measured | verdict |
|---|---|---|
| FT1 | `lift_tyE` by `rfl`, [propext]. | **HOLDS** |
| FT2 | `git diff --name-status a84105c..HEAD` lists ONE file, `A brownfield/Brownfield/S2B/TypedFv.lean`: TypedS, TypedCv and TypedKv unchanged. | **HOLDS** |
| FT3 | `fv_typedB` by `checkT_sound _ _ _ _ (by rfl)`, [propext]. | **HOLDS** |
| FT4 | (a) `ctlE_untyped`, (b) `ctlE_pair` and (c) **`ctlE_nostore` (crc32's store-free checker REFUSES the term)**, each `false` by `rfl`, [propext]. | **HOLDS** |
| FT5 | `ownE_untracked` (Δ₀ = [false, false]) `true` by `rfl`, [propext]. | **HOLDS** |
| FT6 | `fv_wfB` (`Tm.wfB 2`) and `fv_fnOk` by `rfl`, [propext]. | **HOLDS** |
| FT7 | The proof text is TypedKv's (counted on the dry run before the pin; the file is cmp-equal to it). | **HOLDS** |
| FT8 | 73 lines (≤ 90); 1 build (≤ 2), `ticket P2`, committed sources; 3.0 s (< 60 s); all eight printed declarations on [propext]. | **HOLDS** |

**8 of 8 HOLD.**

## Reading
- The largest term typed so far (78 letOps, 29 letE) took 3.0 s, under D6's TypedUv at 56 letOps (2.6 s) by little.
- For the count, the store clause was NOT load-bearing (crc32's checker accepted it); here it is (FT4 (c)), as for D6 and p1.

**Next:** stage 2 (StaticsFv, EnvFv, TransferFv: the static premises, the two-cap EnvRel and the value transfer), pinned first.
