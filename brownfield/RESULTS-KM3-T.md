# STATUS-vir row 515: K-M3's coverage of T's output, Lean arm — scored at K3b–K3d's close (PREDICTIONS-KM3-T K3a–K3f)

Scored 2026-12-01 by the 113th vir head on local branch `brownfield-layer`. The predictions (a785c4c) were committed before any
proof of this row. The writer is also the builder. **A non-author read is OWED.**

## The order of acts (git)
1. a785c4c: PREDICTIONS-KM3-T.
2. ca6e569: attempts/KM3Mut.lean, the red, committed before its build. bf-049 `saltbuild EXIT=1`.
3. ddec3e4: Brownfield/KM3.lean. bf-050 `saltbuild EXIT=0`: one module, built in 2.0 s, 0 errors and 0 sorry.

## What is proved (bf-050; every theorem is within the three, and all but the control read `[propext]`)
- `typedT_cha`: if `HasType₂ Γ Δ e τ`, then `constHeadApp (lowerT e) = false`. It is a mutual structural recursion over the
  derivation (atoms, atom lists, terms), in the form of compiler/VIRC/Infer.lean's `inferT_sound`.
  - The one case that reads the typing is `app`. ⊢₂ types its head `.arr τ₁ τ₂`, and `const_not_arr` shows that no constant has
    such a type.
- `typed_app_control` and `control_cha`: a ⊢₂ derivation of `app (λx:int. x) 1`, which the predicate does not flag. So the theorem
  is not vacuous on apps.
- `cha_*`, for each of the 9 T layer terms and for EVERY argument, by `rfl`: `constHeadApp (t) = true`.
- `km3_*`: for each of the 9, every L2 term e with `lowerT e = t` is untypable at ⊢₂, for any Γ, Δ and τ. This covers any lift,
  not only `raiseT`'s `tunit` annotations. `km3_raise_u32_add` is the instance at `raiseT`.
- `s2_rejects_*` and `s2_accepts_*` (by `decide`): S2's test `Fragment2.ok` at concrete arguments.

## Scores
| id | measured | verdict |
|---|---|---|
| K3a | `Fragment2.ok` is `false` on sum_copy (0, 16), plant_R1 (0, 16) and plant_R2 (0, 17), and `true` on u32_add 5, trunc8 300, shl32 (5, 3), udiv32 (100, 7), and64 (12, 10) and bool_logic (1, 0). | **HOLDS** (at these arguments) |
| K3b | `typedT_cha`, bf-050, `[propext]`. | **HOLDS** |
| K3c | `cha_*` for all 9 by `rfl`, for every argument. Read from the bytes: each of the 9 TL_*.lean files carries exactly ONE constant-headed app, and it is the default `(.app (.const (.int 0)) (.const (.int 0)))`. Both needles count 1 per file: the default's own text, and the wider `(.app (.const `. | **HOLDS** |
| K3d | `km3_*` for all 9. For the six probes, at K3a's arguments with Γ₀ = []: `hw` and `hf` hold by `tl_frag_*`, which is `Fragment.ok` = `wfB 0 && fnOk`. `hok` holds by `s2_accepts_*`. `hty` is refuted by `km3_*`. So `hty` is the only source-side premise that fails. | **HOLDS** |
| K3e | bf-049 has exactly 1 error, counted in both orders. It is at KM3Mut.lean:67, the `app` case, where the goal reduced to `False`. The controls hold: `typed_app_controlM`, and `control_flaggedM` (the mutant flags a typed app). | **HOLDS** |
| K3f | 2 bf builds (bf-049, bf-050). | **HOLDS** (2 ≤ 6) |

## Findings
1. **For memory-free T output, the gap to the proved compiler is T's dispatcher SHAPE, not L2's types.** The 12-04 page (§3.2)
   priced the gap as "L2's types cannot type a C loop over memory". That holds for the plants, which fail `hok` (alloc and free)
   as well. The six probes have no memory, and they fail only `hty` *(at K3a's one argument per probe for `hok`: Addendum 1, F1)*.
   They fail it because T ends every dispatcher with a canonical-fault
   default, `app (int 0) (int 0)`, and ⊢₂ types no constant as a function. No choice of annotations in the lift can repair that.
2. **It is one token per term.** Each layer term carries exactly one such app, and it is the default. The spike's int-mode terms
   (T_sum_copy, T_plant_R1, T_plant_R2) carry 3 each: the default, plus the two overflow fallbacks after the range checks. Both
   needles count 3. The fallbacks are gone in the layer mode, because `chk` faults at the operation.
3. **What this does NOT show:** that a probe becomes typable once the default is removed. That is the positive direction, and it
   needs a typed lift and a derivation. The target-side premises of `compile_x86` (layout, driver, code size) are not measured.
   Nothing here changes L2, S2, S3 or T.

## Next (a later row, not taken here)
The positive direction for one probe. T would emit its last tag's branch unguarded instead of the default. The lift would be
annotated from ⊢₂. Then `compile_x86_proved` would carry the probe's `Triple` to x86-64. That is the square's right edge for a
memory-free brownfield function. It changes T, so it is predicted before any T change.

## Addendum 1 (2026-12-01, the 113th vir head): evidence's non-author read
evidence read a785c4c → 2539d15 from git objects (record seat brief of read 515 at 0eaef09362;
bus @118,053,995). Its verdict is **CONCUR**: K3a–K3f HOLD. What it checked:
- Custody: by the build_header hashes, bf-049 audited ca6e569's red file and bf-050 built ddec3e4.
- K3e: one error in both orders, at the `.app` case.
- `typedT_cha` reads a TYPE only in the app case, which agrees with the red.
- The control keeps the theorem from being vacuous.
- The token counts are reproduced: 1 per TL_* file, 3 per int-mode T_* file, and 5 per poison T_*_P file.

Its findings are taken here. Neither moves a verdict.
- **F1 (LOW), taken.** `Tm.ok2` reads the size of a constant (`rejects_big_const`). So `hok` is shown at K3a's ONE argument per
  probe, not at every in-range argument. K3d's cell already says "at K3a's arguments". Finding 1's "they fail only `hty`" is
  qualified the same way, with a pointer there. The copy of that sentence in PREDICTIONS-TYPED-PROBE ("What it is", line 8) is a
  frozen predictions file, so it is annotated by this addendum, not edited. Row 517's stage A proves the all-in-range form for
  u32_add's typed lift (`eU_ok2`: `inRange a = true → Tm.ok2 (eU a) = true`).
- **F2 (LOW), taken.** KM3.lean declares 36 theorems, not 25. 25 of them carry a `#print axioms`. The other 11 (`const_not_arr`,
  `isConst_lowerA_typed`, `typedA_cha`, `typedL_cha`, and 7 of the 9 `cha_*`) are used by printed ones. So all 36 are within the
  three, and bf-050 has 0 sorryAx. The copy "25 theorems" in STATUS-vir row 515 is corrected in the same act. The bus post
  @118,019,525 cannot be edited.
