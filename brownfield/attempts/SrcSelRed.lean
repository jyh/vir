/-
  STATUS-vir row 801 stage S3a (PREDICTIONS-CARES-WHOLE-X86-S3A): the RED. `sel_head_ret`'s statement with ONE change, the head
  claimed to return ONLY its first arm (`a = a₁`), and its proof text with each branch's disjunct dropped accordingly. The
  else-branch returns a₂, so the claim is false. Expected: ONE error, in the else branch (line 24, by grep).
-/
import Brownfield.S2B.SrcSel

namespace Brownfield.SR.RT
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR

theorem sel_head_ret_first {c a₁ a₂ a : Atom₂} {σ σ' : Store}
    (h : Steps₂ (.ite c (.ret a₁) (.ret a₂), σ) (.ret a, σ')) : a = a₁ ∧ σ' = σ := by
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
        | refl => exact ⟨rfl, rfl⟩
        | step h₃ _ => exact absurd h₃ no_step_ret

end Brownfield.SR.RT
