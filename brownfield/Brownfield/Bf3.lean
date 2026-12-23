/-
  BROWNFIELD spike, BF3's instrument (seat brief §6 and Addendum 1). T's lifted program has NO ⊢₂ typing, in any context, at any
  linear mask Δ and any result type τ. The initial state T passes to its dispatcher carries the `src` region's cap as the atom
  `.const (.cap p)`, and ⊢₂ has no rule that types a cap constant (l2/VIRL2/Typing2.lean: "no capability anywhere … no ⟨p⟩").
  Any lift `e` with `lowerT e = t_sumcopy p n` has that atom at the same position, because `lowerA` maps only `Atom.const` to
  `Opd.const` (compiler/VIRC/Lower.lean). That generalisation is read from `lowerA`'s definition and is not proved here.
-/
import Brownfield.Green

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem no_cap_atom {Γ : Ctx S₂} {p : Int} {τ : Ty₂} : ¬ HasTypeA₂ Γ (.const (.cap p)) τ := by
  intro h; cases h

/-- BF3, kernel-checked for T's lift: no ⊢₂ derivation exists for `eSum p n`. -/
theorem bf3_untypable (p n : Int) (Γ : Ctx S₂) (Δ : List Bool) (τ : Ty₂) : ¬ HasType₂ Γ Δ (eSum p n) τ := by
  intro h
  rw [eSum_app] at h
  cases h with
  | app _ _ ha =>
    cases ha with
    | pair _ h0 =>
      cases h0 with
      | pair _ h1 =>
        cases h1 with
        | pair _ h2 =>
          cases h2 with
          | pair _ h3 =>
            cases h3 with
            | pair _ h4 =>
              cases h4 with
              | pair hc _ => exact no_cap_atom hc

end Brownfield

#print axioms Brownfield.bf3_untypable
