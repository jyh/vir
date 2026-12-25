/-
  [row 745 m2 stages 1-3, PREDICTIONS-HARDENED-MJ-1: DERIVED from TransferMv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 600 stage 2 (PREDICTIONS-M2-STATICS MS3): the three LINK lemmas of D6's TransferUv, re-aimed at m2: the typed
  instance that S2B's chain compiles and the L2 proof's `MJ.eMj'` have one IR program, and both are S1 fragments. Arm (S) carries no
  value, so there is no `mj_value_typed`; stage 4's `mj_noFaultP` uses these three, as D6's `uv_noFaultP` does.
-/
import Brownfield.S2B.StaticsMj
import VIRC.S1

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- MS3: the typed instance and `eMj'` have one IR program. -/
theorem mj_lowerT_link (size fr ua : Int) :
    lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyMj size)) = lowerT (MJ.eMj' ua size fr) := rfl

set_option maxRecDepth 200000 in
theorem mj_frag_typed (size fr ua : Int) :
    Fragment.ok (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyMj size)) = true := rfl

set_option maxRecDepth 200000 in
theorem mj_frag_eMj' (size fr ua : Int) : Fragment.ok (MJ.eMj' ua size fr) = true := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.mj_lowerT_link
#print axioms Brownfield.S2BS.mj_frag_typed
#print axioms Brownfield.S2BS.mj_frag_eMj'
