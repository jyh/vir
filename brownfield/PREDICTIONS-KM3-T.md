# STATUS-vir row 515: K-M3's coverage of T's output, Lean arm (O111 plan item 3) — predictions, pinned BEFORE any proof

Written 2026-11-30 by the 113th vir head on local branch `brownfield-layer`. **No proof file for this row exists when this file is
committed.** The writer is also the builder, so each row is a COUNT read from build logs and git.

## The question
O111's plan item 3 says that the checked compile is written over ANY S1 program, so it covers T's output, and that where it does
not, the gap is named. On the Lean arm the compiler's theorem is `compile_x86` (s3/S3/Cross3.lean), and `compile_x86_proved`
(Proved.lean) is its form for a proved program. It takes an L2 term e. Its four source-side premises are:
- `hty : HasType₂ Γ₀ Δ₀ e τ` (⊢₂);
- `hw : Tm.wfB`;
- `hf : Tm.fnOk`;
- `hok : Tm.ok2` (S2's test; it refuses `alloc` and `free`).

The 12-04 page (§3.2) priced the gap in prose: the last two stages cannot carry T's code because "L2's types cannot type a C loop
over memory". This row measures which premise fails for which T term, by the kernel.

## What it reads (from the tree, before this file)
- ⊢₂ (l2/VIRL2/Typing2.lean) types an `app` only when its head is typed `.arr τ₁ τ₂`. Every rule for a constant gives a base type.
- The two T dispatchers read so far (TL_u32_add.lean, and the spike's sum_copy in attempts/TempMutFreeEarly.lean) end their tag
  chain with the default `.app (.const (.int 0)) (.const (.int 0))`, the canonical fault. The other seven were not read for it.
- `lowerT` is structural and maps `.app a₁ a₂` to `.app (lowerA a₁) (lowerA a₂)`, with `lowerA (.const c) = .const c`.

## The design (DEFAULTS)
- **The predicate is on S1 code:** `constHeadApp` holds of an `app` whose head operand is a constant, anywhere in the code,
  including inside code values. It is a Bool, evaluated by the kernel.
- **The general theorem:** if `HasType₂ Γ Δ e τ`, then `constHeadApp (lowerT e) = false`. It is proved by mutual recursion over
  the term (atoms, atom lists, terms), inverting the derivation at each node.
- **The corollary, for each T term t:** every L2 term e with `lowerT e = t` is untypable at ⊢₂, for any Γ, Δ and τ. This covers ANY
  lift, not only `raiseT`'s `tunit` annotations.
- New code goes in its own file, `Brownfield/KM3.lean`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| K3a | `Fragment2.ok` (S2's test) REJECTS the three plants' lifted layer terms, and ACCEPTS the six probes' at in-range arguments. | `decide` at concrete arguments, in KM3.lean | any other verdict | INFORMED (Fragment2.lean read) |
| K3b | The general theorem (typed ⇒ no constant-headed app in the lowering) is kernel-checked, within the three. | the build log | it cannot be proved | blind |
| K3c | All 9 T layer terms carry a constant-headed app, for EVERY argument, by `rfl`. | the build | any T term lacks one | blind |
| K3d | So for each of the 9, no lift is ⊢₂-typable, and `hty` cannot be met. For the six probes `hty` is the ONLY one of the four source-side premises that fails: `hw` and `hf` hold by `tl_frag_*`, and `hok` by K3a. So for memory-free T output the gap is T's dispatcher SHAPE, not L2's types. | K3a–K3c together | a probe fails another source-side premise | blind |
| K3e | **Red first:** a mutant predicate that flags EVERY app (the head test removed) makes the general theorem unprovable. Its build has EXACTLY one error, in the app case. A positive control in the same file, a ⊢₂ derivation of a term with a λ-headed app, holds. | the red build's log, errors counted in both orders | any other error, or the mutant proves | blind |
| K3f | The row closes in ≤ 6 bf builds. | `saltbuild EXIT=` lines in this row's bf logs | > 6 | blind |

**Not predicted, and not claimed by this row:** that removing the default would make a probe typable. That is the positive
direction (a typed lift and a derivation), and it is left for a later row. The target-side premises of `compile_x86` (layout,
driver, code size) are not measured.

**Scoring:** at K3b–K3d's close, or at 2 vir heads, whichever comes first. **What would show this file wrong:** a row edited after
the first proof file of this row is committed.
