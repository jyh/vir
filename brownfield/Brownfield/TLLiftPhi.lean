/-
  STATUS-vir row 516 (PREDICTIONS-T-PHI PH5): S1 accepts T's LAYER-mode output for C's `&&` and `||` (probes/int/land.c, lor.c),
  which clang -O0 merges with an `i1` phi that T now carries as a state slot. As TLLift.lean does for the other probes, for every
  argument: C2's checked predicate accepts the lifted term (`rfl`), the lift lands exactly on T's term (`rfl`), and so stage S1
  compiles it to exactly T's term. Kept apart from TLLift.lean so that nothing importing TLLift is re-elaborated.
-/
import Brownfield.Lift
import Brownfield.TL_land
import Brownfield.TL_lor

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem tl_frag_land (a b : Int) : Fragment.ok (raiseT (tl_land a b)) = true := rfl
theorem tl_lift_land (a b : Int) : lowerT (raiseT (tl_land a b)) = tl_land a b := rfl
theorem tl_s1_land (a b : Int) : compileS1 (raiseT (tl_land a b)) = some (tl_land a b) := by
  simp [compileS1, tl_frag_land, tl_lift_land]

theorem tl_frag_lor (a b : Int) : Fragment.ok (raiseT (tl_lor a b)) = true := rfl
theorem tl_lift_lor (a b : Int) : lowerT (raiseT (tl_lor a b)) = tl_lor a b := rfl
theorem tl_s1_lor (a b : Int) : compileS1 (raiseT (tl_lor a b)) = some (tl_lor a b) := by
  simp [compileS1, tl_frag_lor, tl_lift_lor]

end Brownfield

#print axioms Brownfield.tl_s1_land
#print axioms Brownfield.tl_s1_lor
