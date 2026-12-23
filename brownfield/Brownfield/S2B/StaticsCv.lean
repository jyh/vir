/-
  STATUS-vir row 571 (PREDICTIONS-S2B-STATICS): the static premises of S2B's `compile_refines_noovf` for crc32_z's typed term
  `eTy` (row 570), and its link to the term the L2 proofs are about. `raiseT ∘ lowerT` sets every annotation to `tunit`.
-/
import Brownfield.S2B.TypedCv
import Brownfield.S2B.ComposeT
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BT
open VIRC VIRL1 VIRL2

/-- The typed term under its two `ofInt .w64` binds. It names no crc or len. -/
def cvBody : Tm₂ :=
  match eTy 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ b) => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem cvBody_ok2 : Tm.ok2 cvBody = true := by rfl

set_option maxRecDepth 200000 in
/-- SF1: S2's constant-range test holds exactly when crc and len are in range. -/
theorem cv_ok2 (crc len : Int) (h1 : inRange crc = true) (h2 : inRange len = true) : Tm.ok2 (eTy crc len) = true := by
  show ((inRange crc && true) && ((inRange len && true) && Tm.ok2 cvBody)) = true
  rw [h1, h2, cvBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- SF1's control: a crc out of range fails it. -/
theorem ctl_ok2_big : Tm.ok2 (eTy (2 ^ 63) 0) = false := by rfl

set_option maxRecDepth 200000 in
/-- SF2: the table's length does not depend on crc or len … -/
theorem cv_hT_len (crc len : Int) :
    (lower2T Γc (eTy crc len) []).2.length = (lower2T Γc (eTy 0 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem cv_hT (crc len : Int) : (lower2T Γc (eTy crc len) []).2.length < 2 ^ 64 := by
  rw [cv_hT_len]; decide

/-- SF3: the two caps are good values, one per Γ₀ slot. -/
theorem cv_good (g b : Int) : Good [.const (.cap g), .const (.cap b)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem cv_hlen (g b : Int) : ([.const (.cap g), .const (.cap b)] : List Atom₂).length = Γc.length := rfl

set_option maxRecDepth 200000 in
/-- SF4: S2B's source instance and the L2 proofs' `eCv'` differ only in annotations. -/
theorem cv_link (crc len g b : Int) :
    raiseT (lowerT (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len))) = CVS.eCv' crc b len g := rfl

end Brownfield.S2BT

#print axioms Brownfield.S2BT.cv_ok2
#print axioms Brownfield.S2BT.ctl_ok2_big
#print axioms Brownfield.S2BT.cv_hT
#print axioms Brownfield.S2BT.cv_good
#print axioms Brownfield.S2BT.cv_hlen
#print axioms Brownfield.S2BT.cv_link
