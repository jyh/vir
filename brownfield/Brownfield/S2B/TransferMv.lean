/-
  STATUS-vir row 600 stage 2 (PREDICTIONS-M2-STATICS MS3): the three LINK lemmas of D6's TransferUv, re-aimed at m2: the typed
  instance that S2B's chain compiles and the L2 proof's `MV.eMv'` have one IR program, and both are S1 fragments. Arm (S) carries no
  value, so there is no `mv_value_typed`; stage 4's `mv_noFaultP` uses these three, as D6's `uv_noFaultP` does.
-/
import Brownfield.S2B.StaticsMv
import VIRC.S1

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- MS3: the typed instance and `eMv'` have one IR program. -/
theorem mv_lowerT_link (size fr ua : Int) :
    lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyM size)) = lowerT (MV.eMv' ua size fr) := rfl

set_option maxRecDepth 200000 in
theorem mv_frag_typed (size fr ua : Int) :
    Fragment.ok (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyM size)) = true := rfl

set_option maxRecDepth 200000 in
theorem mv_frag_eMv' (size fr ua : Int) : Fragment.ok (MV.eMv' ua size fr) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.mv_lowerT_link
#print axioms Brownfield.S2BS.mv_frag_typed
#print axioms Brownfield.S2BS.mv_frag_eMv'
