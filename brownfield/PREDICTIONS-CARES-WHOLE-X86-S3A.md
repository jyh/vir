# PREDICTIONS-CARES-WHOLE-X86-S3A — STATUS-vir row 801, stage S3a: SrcInRange through a select (pinned before the builds)

Written 2026-12-06 by the 190th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-794 and bf-795.** The objects
are committed with this file. PLAN-CARES-WHOLE-X86-S3 §3 and §4 S3a.

## What is new, and why
The whole of c-ares has four LLVM selects that T writes as `letE (ite (not [var k]) (ret c₁) (ret c₂)) rest`, with constant
arms (b4, b52; read by grep from TL_cares_whole_mcvj.lean, two pairs). Stage 3 has `srcR_letE` and `srcR_iteB`, but no
lemma for what a select's head returns. `pj_head_ret` (S2B/SrcRJ.lean:47) is that lemma for the poison join only.
`Brownfield/S2B/SrcSel.lean` (67 lines, hand-written, generic) adds:
- `sel_head_ret`: the head returns a₁ or a₂ on an unchanged store. It is `pj_head_ret`'s case split, with both arms `ret`.
- `srcR_sel`.
- A witness `example`: a select on a data Boolean, in range.
- The stepper `vrunRSNJS`: the select arm first, then StepJ's `vstepRSNJ`. StepJ is not edited.

The red, `attempts/SrcSelRed.lean` (27 lines), states `sel_head_ret` with the head claimed to return ONLY a₁, and uses the
same proof text with each branch returning `⟨rfl, rfl⟩`.

## Predictions
| id | prediction |
|---|---|
| SA1 | bf-794 `Brownfield.S2B.SrcSel`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `sel_head_ret` and `srcR_sel` each on a subset of `[propext, Classical.choice, Quot.sound]`; the witness example elaborates (inside EXIT=0). |
| SA2 | The red only after bf-794 reads `EXIT=0`. bf-795 `attempts/SrcSelRed.lean`: `saltbuild EXIT=1`, exactly ONE error in both orders, on **line 24** (the else branch's `refl`, where a = a₂). |
| SA3 | 2 logs. |

## Not tested here
Whether `vrunRSNJS` reaches the four real sites is S3c's to measure, on b4 and b52.
