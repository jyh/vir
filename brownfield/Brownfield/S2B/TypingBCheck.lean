/-
  STATUS-vir row 568 SP3 (PREDICTIONS-S2B-PROBE): TypingB's weakening binds. A cap-typed variable is an atom under TypingB, and ⊢₂
  refuses it (HasTypeA₂.var needs `hasCap τ = false`, and `hasCap tcap` is true). Without this pair, a green Sim2B could be a copy
  of ⊢₂ under another name.
-/
import Brownfield.S2B.TypingB
import VIRL2.Typing2

namespace Brownfield.S2B
open VIRL1 VIRL2

/-- TypingB admits a cap-typed variable as an atom. -/
theorem capvar_B : HasTypeAB ([tcap] : Ctx S₂) (.var 0) tcap := .var rfl rfl

/-- ⊢₂ refuses the same atom. -/
theorem capvar_not2 : ¬ HasTypeA₂ ([tcap] : Ctx S₂) (.var 0) tcap := by
  intro h
  cases h with
  | var _ hc => revert hc; decide

end Brownfield.S2B

#print axioms Brownfield.S2B.capvar_B
#print axioms Brownfield.S2B.capvar_not2
