/-
  BF2's stated form: the equality decided by `decide` on a derived `DecidableEq` for S1's code, at one concrete argument. Kept apart
  from Lift.lean so a failure here is visible on its own.
-/
import Brownfield.Lift

namespace Brownfield
open VIRC VIRL1 VIRL2

deriving instance DecidableEq for VIRC.Opd, VIRC.Code

theorem lift_sum_decide : lowerT (eSum 0 5) = t_sumcopy 0 5 := by decide

end Brownfield

#print axioms Brownfield.lift_sum_decide
