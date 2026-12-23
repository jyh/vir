/-
  STATUS-vir row 600 stage 2 (PREDICTIONS-M2-STATICS MS1): the static premises of S2B's `compile_refines_noovf` for m2's typed term
  `eTyM` (stage 1), and its link to the term the L2 proof is about (`MV.eMv'`, stage 0b). D6's StaticsUv, re-aimed: ONE
  `ofInt .w64` bind (size), and Γ₀ = [CAP_from, CAP_user_args].
-/
import Brownfield.S2B.TypedMv
import Brownfield.S2B.ComposeT
import Brownfield.GreenUnescM2Cv
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its one `ofInt .w64` bind. It names no size. -/
def mvBody : Tm₂ :=
  match eTyM 0 with
  | .letOp _ _ _ b => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem mvBody_ok2 : Tm.ok2 mvBody = true := by rfl

set_option maxRecDepth 200000 in
/-- MS1: S2's constant-range test holds when size is in range. -/
theorem mv_ok2 (size : Int) (h1 : inRange size = true) : Tm.ok2 (eTyM size) = true := by
  show ((inRange size && true) && Tm.ok2 mvBody) = true
  rw [h1, mvBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- MS1's control: a size out of range fails it. -/
theorem ctlM_ok2_big : Tm.ok2 (eTyM (2 ^ 63)) = false := by rfl

set_option maxRecDepth 200000 in
/-- MS1: the table's length does not depend on size … -/
theorem mv_hT_len (size : Int) : (lower2T Γm (eTyM size) []).2.length = (lower2T Γm (eTyM 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem mv_hT (size : Int) : (lower2T Γm (eTyM size) []).2.length < 2 ^ 64 := by
  rw [mv_hT_len]; decide

/-- MS1: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (from first). -/
theorem mv_good (fr ua : Int) : Good [.const (.cap fr), .const (.cap ua)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem mv_hlen (fr ua : Int) : ([.const (.cap fr), .const (.cap ua)] : List Atom₂).length = Γm.length := rfl

set_option maxRecDepth 200000 in
/-- MS1: S2B's source instance and the L2 proof's `eMv'` differ only in annotations. -/
theorem mv_link (size fr ua : Int) :
    raiseT (lowerT (instL 0 [.const (.cap ua), .const (.cap fr)] (eTyM size))) = MV.eMv' ua size fr := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.mv_ok2
#print axioms Brownfield.S2BS.ctlM_ok2_big
#print axioms Brownfield.S2BS.mv_hT
#print axioms Brownfield.S2BS.mv_good
#print axioms Brownfield.S2BS.mv_hlen
#print axioms Brownfield.S2BS.mv_link
