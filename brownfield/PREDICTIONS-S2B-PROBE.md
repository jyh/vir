# STATUS-vir row 568: the S2-B probe — does S2's simulation re-run, by renames alone, over a typing that admits caps? Predictions pinned before any file of it

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`, after SURVEY-S2B-TYPING (f6318d2), whose §4 names this
probe. **When this file is committed:** no generator and no Lean exist for this row.

## The object
- **TypingB.lean** (Brownfield/S2B/): l2/VIRL2/Typing2.lean with exactly three definitions weakened and every constructor's arity
  kept. `hasCapB` is `fun _ => false`; `MaskB.empty` and `MaskB.only` are `True`; `SplitB` keeps Split's four cases and adds
  `both : SplitB Δ Δ₁ Δ₂ → SplitB (true :: Δ) (true :: Δ₁) (true :: Δ₂)`. The judgements are renamed `HasTypeB`, `HasTypeAB` and
  `HasTypeLB`, in namespace VIRL2.
- **InferB.lean:** Infer.lean's two soundness theorems only, restated over TypingB as `inferA_soundB` and `inferT_soundB`. The
  inference functions are Infer's own, unchanged, because Table and Layout read them.
- **Sim2B.lean:** compiler/VIRC/Sim2.lean under five renames (the three judgements and the two theorems), with one import added, in
  namespace VIRC.
- All three are written by tools/mk_s2b_probe.py from the tree's own files. Each replacement is asserted to occur, and the
  generator prints its counts.

## Predictions
| id | prediction |
|---|---|
| SP1 | **The generator applies only what is named above.** Each weakened definition replaces its original text exactly once, and every rename fires at least once. A `diff` of each generated file against its source, with the renames undone, shows only the three definitions (TypingB), the theorem subset (InferB) and the import and header lines (Sim2B). |
| SP2 | **Sim2B is GREEN with 0 proof edits:** `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. `#print axioms VIRC.sim2_step` (Sim2B's copy) prints only `propext`, `Classical.choice` and `Quot.sound`. This is SURVEY §2's hypothesis: S2 destructures ⊢₂ but uses no cap-freeness, mask or ownership fact. |
| SP3 | **The weakening binds** (TypingBCheck.lean, same build). `HasTypeAB [tcap] (.var 0) tcap` holds, and `¬ HasTypeA₂ [tcap] (.var 0) tcap` holds too: the original refuses a cap-typed variable as an atom, and TypingB admits it. Both are GREEN. |
| SP4 | **Budget:** ≤ 3 builds to green. If any proof needs an edit, the count of edited sites IS the finding: the rate for SURVEY §4's parts (i) and (iii). Each edit is then a named, per-site patch in the generator, never a hand edit of a generated file, and SP2 is scored FALSE with that count. |

**What would show this file wrong:** a red at a site where Sim2 used a weakened fact by unfolding (`simp` or `decide` seeing
`Mask.empty`, or a `cases` on `Split`); a rename that changes meaning (a name resolved to a different declaration); a row edited after
the generator ran.
