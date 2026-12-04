/- Row 684 (O95, L5): the RED control for probes/L5Wit3.lean, one red per family:
   - correct₅ at bS asked for the output #[7] (DEFLATE's run gives #[]): ONE error, in `red_correct₅`;
   - ce_step asked for a ⟶₅ step from ι M1 back to ι M1 (M1's first step changes the term): ONE error, in `red_ce_step`.
   Expected: exactly TWO errors. -/
import VIRL5

namespace VIRL5.W684R
open VIRL1 VIRL2 VIRL5 VIRDeflate.Step

def bS : Array Nat := #[1, 0, 0, 255, 255]

theorem bS_bytes : ∀ x ∈ bS, x < 256 := by
  intro x hx
  simp [bS] at hx
  omega

theorem bS_spec : VIRDeflate.run false bS 0 = .ok #[] := by
  have h : (VIRDeflate.run false bS 0).toOption = some #[] := by decide +kernel
  generalize VIRDeflate.run false bS 0 = r at h ⊢
  cases r <;> simp_all [Except.toOption]

theorem red_correct₅ : ∃ k σ', iterS₅ 0 k (initStore bS 0 false 0) = some σ' ∧ modeOf 0 σ' = mDONE ∧
    outOf 0 bS.size σ' = #[7] :=
  ((correct₅ bS 0 false 0 bS_bytes).1 #[7]).2 bS_spec

def c1 : VIRL2.Config := (VIRL2.stepFn₂ VIRL2.M1 (Store.empty ⊎ Store.empty)).getD (VIRL2.M1, Store.empty)

set_option maxRecDepth 100000 in
theorem M1_step1 : VIRL2.stepFn₂ VIRL2.M1 (Store.empty ⊎ Store.empty) = some c1 := rfl

theorem red_ce_step : Step₅ (ιE VIRL2.M1, Store.empty ⊎ Store.empty) (ιE VIRL2.M1, c1.2) :=
  (ce_step VIRL2.M1 _ _).2 ⟨VIRL2.M1, c1.2, VIRL2.stepFn₂_sound M1_step1, rfl⟩

end VIRL5.W684R

#print axioms VIRL5.W684R.red_correct₅
#print axioms VIRL5.W684R.red_ce_step
