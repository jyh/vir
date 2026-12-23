# RESULTS-CARES-WHOLE-X86-S3A — STATUS-vir row 801, stage S3a: SrcInRange through a select

Scored 2026-12-06 by the 190th vir head against PREDICTIONS-CARES-WHOLE-X86-S3A. Two logs: bf-794 and bf-795. **3 of 3 HOLD.**

## Verdict
Stage 3 now has a rule for the LLVM select T writes as `letE (ite c (ret a₁) (ret a₂)) rest`. `sel_head_ret` shows that the
head returns one of its arms on an unchanged store. `srcR_sel` is the rule, and `vrunRSNJS` is the stepper that tries it
first. All three are generic and in Brownfield/S2B/SrcSel.lean. They are green at the first build, on the three standard
axioms. The red claims that the head returns only its first arm, and it fails exactly where the else branch returns the
second.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| SA1 | bf-794 `Brownfield.S2B.SrcSel`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, built in 4.3 s. `sel_head_ret` and `srcR_sel` each on `[propext, Classical.choice, Quot.sound]`. The witness example elaborates inside EXIT=0. | **HOLDS** |
| SA2 | Built after bf-794 read `EXIT=0`. bf-795 `attempts/SrcSelRed.lean`: `saltbuild EXIT=1`; ONE error (`:L:C: error` 1, `^error:` 0) at **24:25**, "Application type mismatch": `rfl` is expected to have type `a₂ = a₁`. | **HOLDS** |
| SA3 | 2 logs. | **HOLDS** |

## Limits
- The stepper arm is not yet run on the whole's four sites (b4, b52). That is S3c's measurement (PLAN-CARES-WHOLE-X86-S3 §4).
- The witness example's test is a data Boolean under `not`, the same shape as the whole's sites. Its arms are Int constants;
  the whole's arms are `bits` constants.
