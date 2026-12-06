/-
  STATUS-vir row 801 stage S3a (PREDICTIONS-CARES-WHOLE-X86-S3A; HAND-WRITTEN, generic: names no program). `SrcInRange` through an
  LLVM `select` as T writes it: `letE (ite c (ret a₁) (ret a₂)) rest` (the whole of c-ares has four, at b4 and b52, each with
  constant arms; PLAN-CARES-WHOLE-X86-S3 §3). SrcRJ's `pj_head_ret` is the poison join's head; this is the select's:
  - `sel_head_ret`: the head returns a₁ or a₂, on the store it started with;
  - `srcR_sel`: the statement is in range when its test and both arms are, and the rest is at each arm's value;
  - `vstepRSNJS`/`vrunRSNJS`: StepJ's `vstepRSNJ` with the select arm tried FIRST (its pattern, a `ret` in both arms, matches
    no poison join, whose else arm is a `letE`).
  SrcR, SrcRS, SrcRJ, SrcRN and StepJ are not edited.
-/
import Brownfield.S2B.StepJ

namespace Brownfield.SR
open VIRC VIRL1 VIRL2 Brownfield

/-- **sel_head_ret.** A select's head returns one of its two arms, on the store it started with. -/
theorem sel_head_ret {c a₁ a₂ a : Atom₂} {σ σ' : Store}
    (h : Steps₂ (.ite c (.ret a₁) (.ret a₂), σ) (.ret a, σ')) : (a = a₁ ∨ a = a₂) ∧ σ' = σ := by
  cases h with
  | step h₁ h₂ =>
    cases h₁ with
    | pure hp =>
      cases hp with
      | iteT _ _ =>
        cases h₂ with
        | refl => exact ⟨.inl rfl, rfl⟩
        | step h₃ _ => exact absurd h₃ no_step_ret
      | iteF _ _ =>
        cases h₂ with
        | refl => exact ⟨.inr rfl, rfl⟩
        | step h₃ _ => exact absurd h₃ no_step_ret

/-- **srcR_sel.** A select is in range when its test and both arms are, and the rest is in range at each arm's value. -/
theorem srcR_sel {τ : Ty₂} {c a₁ a₂ v₁ v₂ : Atom₂} {rest : Tm₂} {σ : Store} (hc : Atom.InR₂ c)
    (h₁ : Atom.InR₂ a₁) (h₂ : Atom.InR₂ a₂) (hv₁ : Atom.eval a₁ = some v₁) (hv₂ : Atom.eval a₂ = some v₂)
    (hr₁ : SrcInRange (rest.subst 0 v₁, σ)) (hr₂ : SrcInRange (rest.subst 0 v₂, σ)) :
    SrcInRange (.letE τ (.ite c (.ret a₁) (.ret a₂)) rest, σ) :=
  srcR_letE (Brownfield.SRS.srcR_iteB hc (srcR_ret h₁) (srcR_ret h₂)) (fun a v σ' hs hv => by
    obtain ⟨ha | ha, rfl⟩ := sel_head_ret hs
    · subst ha; rw [hv₁] at hv; cases hv; exact hr₁
    · subst ha; rw [hv₂] at hv; cases hv; exact hr₂)

/-- A witness that `srcR_sel` applies: a select on a data Boolean b, whose rest returns the selected constant. -/
example (b : Bool) (σ : Store) :
    SrcInRange (.letE tunit (.ite (.prim .not [.const (.bool b)]) (.ret (.const (.int 1))) (.ret (.const (.int 2))))
      (.ret (.var 0)), σ) :=
  srcR_sel (by hinr [Atom.InR₂]) (inR_of_noPrim rfl) (inR_of_noPrim rfl) rfl rfl
    (srcR_ret (inR_of_noPrim rfl)) (srcR_ret (inR_of_noPrim rfl))

end Brownfield.SR

namespace Brownfield
open VIRC VIRL1 VIRL2

macro "vstepRSNJS" : tactic => `(tactic| first
  | refine Brownfield.SR.srcR_sel (by hinr [Atom.InR₂]) (Brownfield.SR.inR_of_noPrim rfl) (Brownfield.SR.inR_of_noPrim rfl)
      rfl rfl ?_ ?_
  | vstepRSNJ)

syntax "vrunRSNJS " ident : tactic
macro_rules
  | `(tactic| vrunRSNJS $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSNJS; try vnorm $h))))

end Brownfield

#print axioms Brownfield.SR.sel_head_ret
#print axioms Brownfield.SR.srcR_sel
