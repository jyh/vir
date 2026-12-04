/- Row 671 (O95, L1): the RED control for probes/L1Wit.lean. The same decided step of K2, with preservation₁ asked for a type the
   program does not have (bool for int). Expected: exactly ONE error, at the `K2_typed` argument of `red_preservation₁`. -/
import VIRL1

namespace VIRL1.W671R
open VIRL1 VIRL1.L1

def K2' : Tm₁ := (stepFn K2).getD K2

theorem K2_stepFn : stepFn K2 = some K2' := rfl

theorem red_preservation₁ : HasType E₁ [] K2' tbool :=
  preservation₁ (stepFn_sound K2_stepFn) K2_typed

end VIRL1.W671R
