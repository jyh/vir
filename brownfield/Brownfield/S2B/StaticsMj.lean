/-
  [row 745 m2 stages 1-3, PREDICTIONS-HARDENED-MJ-1: DERIVED from StaticsMv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 600 stage 2 (PREDICTIONS-M2-STATICS MS1): the static premises of S2B's `compile_refines_noovf` for m2's typed term
  `eTyMj` (stage 1), and its link to the term the L2 proof is about (`MJ.eMj'`, stage 0b). D6's StaticsUv, re-aimed: ONE
  `ofInt .w64` bind (size), and Γ₀ = [CAP_from, CAP_user_args].
-/
import Brownfield.S2B.TypedMj
import Brownfield.S2B.ComposeT
import Brownfield.GreenUnescM2CvJ
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its one `ofInt .w64` bind. It names no size. -/
def mjBody : Tm₂ :=
  match eTyMj 0 with
  | .letOp _ _ _ b => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem mjBody_ok2 : Tm.ok2 mjBody = true := by rfl

set_option maxRecDepth 200000 in
/-- MS1: S2's constant-range test holds when size is in range. -/
theorem mj_ok2 (size : Int) (h1 : inRange size = true) : Tm.ok2 (eTyMj size) = true := by
  show ((inRange size && true) && Tm.ok2 mjBody) = true
  rw [h1, mjBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- MS1's control: a size out of range fails it. -/
theorem ctlMj_ok2_big : Tm.ok2 (eTyMj (2 ^ 63)) = false := by rfl

set_option maxRecDepth 200000 in
/-- MS1: the table's length does not depend on size … -/
theorem mj_hT_len (size : Int) : (lower2T Γmj (eTyMj size) []).2.length = (lower2T Γmj (eTyMj 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem mj_hT (size : Int) : (lower2T Γmj (eTyMj size) []).2.length < 2 ^ 64 := by
  rw [mj_hT_len]; decide

/-- MS1: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (from first). -/
theorem mj_good (fr ua : Int) : Good [.const (.cap fr), .const (.cap ua)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem mj_hlen (fr ua : Int) : ([.const (.cap fr), .const (.cap ua)] : List Atom₂).length = Γmj.length := rfl

set_option maxRecDepth 200000 in
/-- MS1: S2B's source instance and the L2 proof's `eMj'` differ only in annotations. -/
theorem mj_link (size fr ua : Int) :
    raiseT (lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyMj size))) = MJ.eMj' ua size fr := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.mj_ok2
#print axioms Brownfield.S2BS.ctlMj_ok2_big
#print axioms Brownfield.S2BS.mj_hT
#print axioms Brownfield.S2BS.mj_good
#print axioms Brownfield.S2BS.mj_hlen
#print axioms Brownfield.S2BS.mj_link
