/-
  STATUS-vir row 991, the control of TotalOf.lean: a program that calls itself for ever. Every triple holds of it, because it never
  returns and never faults; no total triple does, from any store (`spin_not_total`, which is what carries the point). `totalise` refuses the
  partial proof at the step where that proof takes `Triple` apart; it would refuse a sound proof at such a step too.
-/
import Brownfield.TotalOf

namespace Brownfield.TotalOfControl
open VIRC VIRL1 VIRL2 Brownfield.TH

def spin : Tm₂ := .app (.fix tunit tunit (.app (.var 1) (.var 0))) (.const .unit)

theorem spin_step : Step spin spin := by
  have h : Step spin (((Tm.app (.var 1) (.var 0) : Tm₂).subst 0 (.const (.unit : Const) : Atom₂)).subst 0
      (.fix tunit tunit (.app (.var 1) (.var 0)) : Atom₂)) := .appFix rfl rfl
  exact h

theorem spin_only {σ c} (h : Steps₂ (spin, σ) c) : c = (spin, σ) := by
  generalize hc : (spin, σ) = c₀ at h
  induction h with
  | refl => rfl
  | step h₁ _ ih =>
    subst hc
    obtain rfl := det_app spin_step _ _ h₁
    exact ih rfl

/-- Partial correctness says that the loop returns a value with a false postcondition. -/
theorem spin_partial (P : Assn) : Triple P spin (fun _ _ => False) := by
  intro σ σf _ _ _
  refine ⟨fun c hc hf => ?_, fun a σ' hc => ?_⟩
  · rw [spin_only hc] at hf; exact hf.2 _ (.pure spin_step)
  · exact absurd (congrArg Prod.fst (spin_only hc)) (by simp [spin])

/-- No total triple holds of it, whatever the postcondition, from a precondition that some store meets. -/
theorem spin_not_total {P : Assn} {Q : Atom₂ → Assn} {σ : Store} (hP : P σ) (hw : Store.WF (σ ⊎ Store.empty)) :
    ¬ TripleH P spin Q := by
  intro h
  obtain ⟨a, σ', hs⟩ := h.2 σ Store.empty hP (disj_symm (disj_empty_left σ)) hw
  exact absurd (congrArg Prod.fst (spin_only hs)) (by simp [spin])

end Brownfield.TotalOfControl

/-- error: totalise: the kernel refuses the total twin of Brownfield.TotalOfControl.spin_partial -/
#guard_msgs (error, substring := true) in
totalise Brownfield.TotalOfControl.spin_partial

/-- error: Unknown constant `Brownfield.TotalOfControl.spin_partial.tot` -/
#guard_msgs (error, substring := true) in
#print Brownfield.TotalOfControl.spin_partial.tot

#print axioms Brownfield.TotalOfControl.spin_partial
#print axioms Brownfield.TotalOfControl.spin_not_total
