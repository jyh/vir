/-
  STATUS-vir row 801 stage S3c-0 (HAND-WRITTEN, generic: names no program). `SrcInRange` through T's `--gep-chain` join, the
  poison join's twin whose probe is a REAL load: `letE (ite c (ret 0) (letE (ret k) (load [var 0, i]; ret 0))) rest`, with i the
  probe's index (the chain's offset − 1), not the constant −1 of `--poison-join` (SrcRJ's `pj_head_ret` rests on that load never
  stepping, `opStep_load_neg`). The whole of c-ares has them at b13, b14, b46 and b51 (PLAN-CARES-WHOLE-X86-S3 §2).
  - `opStep_load_same`: a load changes no store;
  - `gc_head_ret`: the join's head returns only `0`, on the store it started with, whatever its index;
  - `srcR_gc`: the statement is in range when its test and its else arm are, and the rest is at `0`;
  - `vstepRSNJG`/`vrunRSNJG`: StepJ's `vstepRSNJ` with `srcR_gc` tried LAST (a poison join still meets `srcR_pj` first).
  SrcR, SrcRS, SrcRJ, SrcRN, StepJ and SrcSel are not edited.
-/
import Brownfield.S2B.SrcSel

namespace Brownfield.SR
open VIRC VIRL1 VIRL2 Brownfield

/-- A load changes no store. -/
theorem opStep_load_same {vs : List Atom₂} {σ : Store} {r : Atom₂ × Store} (h : opStep .load vs σ = some r) : r.2 = σ := by
  unfold opStep at h
  split at h
  all_goals first
    | contradiction
    | (simp at h; done)
    | (simp at h; obtain ⟨_, _, rfl⟩ := h; rfl)

/-- **gc_head_ret.** T's `--gep-chain` join head returns only `0`, on the store it started with: its else arm's probe is a load,
  which returns its cell on the same store, and then `ret 0`. -/
theorem gc_head_ret {τ τ' : Ty₂} {c k i a : Atom₂} {σ σ' : Store}
    (h : Steps₂ (.ite c (.ret (.const (.int 0)))
      (.letE τ (.ret k) (.letOp .load [.var 0, i] τ' (.ret (.const (.int 0))))), σ) (.ret a, σ')) :
    a = .const (.int 0) ∧ σ' = σ := by
  cases h with
  | step h₁ h₂ =>
    cases h₁ with
    | pure hp =>
      cases hp with
      | iteT _ _ =>
        cases h₂ with
        | refl => exact ⟨rfl, rfl⟩
        | step h₃ _ => exact absurd h₃ no_step_ret
      | iteF _ _ =>
        cases h₂ with
        | step h₃ h₄ =>
          rcases step₂_letE_inv h₃ with ⟨e₁', σ'', hs, -⟩ | ⟨a', v, he, hv, hc⟩
          · exact absurd hs no_step_ret
          · cases hc
            simp only [Tm.subst, Atom.substL, Atom.subst] at h₄
            cases h₄ with
            | step h₅ h₆ =>
              cases h₅ with
              | pure hp' => cases hp'
              | op hvs hop =>
                have hσ := opStep_load_same hop
                simp only [Tm.subst, Atom.subst] at h₆
                cases h₆ with
                | refl => exact ⟨rfl, hσ⟩
                | step h₇ _ => exact absurd h₇ no_step_ret

/-- **srcR_gc.** A `--gep-chain` join is in range when its test and its else arm are, and the rest is at `0`. -/
theorem srcR_gc {τ τ₁ τ₂ : Ty₂} {c k i : Atom₂} {rest : Tm₂} {σ : Store} (hc : Atom.InR₂ c)
    (helse : SrcInRange (.letE τ₁ (.ret k) (.letOp .load [.var 0, i] τ₂ (.ret (.const (.int 0)))), σ))
    (hrest : SrcInRange (rest.subst 0 (.const (.int 0)), σ)) :
    SrcInRange (.letE τ (.ite c (.ret (.const (.int 0)))
      (.letE τ₁ (.ret k) (.letOp .load [.var 0, i] τ₂ (.ret (.const (.int 0)))))) rest, σ) :=
  srcR_letE (Brownfield.SRS.srcR_iteB hc (srcR_ret (inR_of_noPrim rfl)) helse)
    (fun a v σ' hs hv => by obtain ⟨rfl, rfl⟩ := gc_head_ret hs; cases hv; exact hrest)

end Brownfield.SR

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- StepJ's `vstepRSNJ`, then the gep-chain join (LAST: a poison join, whose index is the constant −1, still meets `srcR_pj`). -/
macro "vstepRSNJG" : tactic => `(tactic| first
  | vstepRSNJ
  | refine Brownfield.SR.srcR_gc (by hinr [Atom.InR₂]) ?_ ?_)

syntax "vrunRSNJG " ident : tactic
macro_rules
  | `(tactic| vrunRSNJG $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSNJG; try vnorm $h))))

end Brownfield

#print axioms Brownfield.SR.opStep_load_same
#print axioms Brownfield.SR.gc_head_ret
#print axioms Brownfield.SR.srcR_gc
