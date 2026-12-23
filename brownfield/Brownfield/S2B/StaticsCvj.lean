/-
  [row 750 crc32 stages 1-3, PREDICTIONS-HARDENED-CJ-1: DERIVED from StaticsCv.lean by token renames (tools/mk_crc32_cvj_s123.py) for the HARDENED (`--cap-var --poison-join`) term]
  STATUS-vir row 571 (PREDICTIONS-S2B-STATICS): the static premises of S2B's `compile_refines_noovf` for crc32_z's typed term
  `eTyj` (row 570), and its link to the term the L2 proofs are about. `raiseT ∘ lowerT` sets every annotation to `tunit`.
-/
import Brownfield.S2B.TypedCvj
import Brownfield.S2B.ComposeT
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BT
open VIRC VIRL1 VIRL2

/-- The typed term under its two `ofInt .w64` binds. It names no crc or len. -/
def cvjBody : Tm₂ :=
  match eTyj 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ b) => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem cvjBody_ok2 : Tm.ok2 cvjBody = true := by rfl

set_option maxRecDepth 200000 in
/-- SF1: S2's constant-range test holds exactly when crc and len are in range. -/
theorem cvj_ok2 (crc len : Int) (h1 : inRange crc = true) (h2 : inRange len = true) : Tm.ok2 (eTyj crc len) = true := by
  show ((inRange crc && true) && ((inRange len && true) && Tm.ok2 cvjBody)) = true
  rw [h1, h2, cvjBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- SF1's control: a crc out of range fails it. -/
theorem ctlj_ok2_big : Tm.ok2 (eTyj (2 ^ 63) 0) = false := by rfl

set_option maxRecDepth 200000 in
/-- SF2: the table's length does not depend on crc or len … -/
theorem cvj_hT_len (crc len : Int) :
    (lower2T Γcj (eTyj crc len) []).2.length = (lower2T Γcj (eTyj 0 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem cvj_hT (crc len : Int) : (lower2T Γcj (eTyj crc len) []).2.length < 2 ^ 64 := by
  rw [cvj_hT_len]; decide

/-- SF3: the two caps are good values, one per Γ₀ slot. -/
theorem cvj_good (g b : Int) : Good [.const (.cap g), .const (.cap b)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem cvj_hlen (g b : Int) : ([.const (.cap g), .const (.cap b)] : List Atom₂).length = Γcj.length := rfl

set_option maxRecDepth 200000 in
/-- SF4: S2B's source instance and the L2 proofs' `eCvj'` differ only in annotations. -/
theorem cvj_link (crc len g b : Int) :
    raiseT (lowerT (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len))) = CVSJ.eCvj' crc b len g := rfl

end Brownfield.S2BT

#print axioms Brownfield.S2BT.cvj_ok2
#print axioms Brownfield.S2BT.ctlj_ok2_big
#print axioms Brownfield.S2BT.cvj_hT
#print axioms Brownfield.S2BT.cvj_good
#print axioms Brownfield.S2BT.cvj_hlen
#print axioms Brownfield.S2BT.cvj_link
