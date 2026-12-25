/-
  STATUS-vir row 705 stage 2 (PREDICTIONS-SUDO-P1-STATICS PS1, PS2): the static premises of S2B's `compile_refines_noovf` for
  p1's typed term `eTyUp` (stage 1), and its link to the term the L2 proofs are about (`UP.eUp'`, stage 0b). D6's StaticsUv,
  names changed by tools/mk_unesc_p1_s2.py: two `ofInt .w64` binds (size, k), and Γ₀ = [CAP_from, CAP_user_args].
-/
import Brownfield.S2B.TypedUp
import Brownfield.S2B.ComposeT
import Brownfield.GreenUnescD6P1CvV
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its two `ofInt .w64` binds. It names no size or k. -/
def upBody : Tm₂ :=
  match eTyUp 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ b) => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem upBody_ok2 : Tm.ok2 upBody = true := by rfl

set_option maxRecDepth 200000 in
/-- PS1: S2's constant-range test holds when size and k are in range. -/
theorem up_ok2 (size k : Int) (h1 : inRange size = true) (h2 : inRange k = true) : Tm.ok2 (eTyUp size k) = true := by
  show ((inRange size && true) && ((inRange k && true) && Tm.ok2 upBody)) = true
  rw [h1, h2, upBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- US1's control: a size out of range fails it. -/
theorem ctlUp_ok2_big : Tm.ok2 (eTyUp (2 ^ 63) 0) = false := by rfl

set_option maxRecDepth 200000 in
/-- PS2: the table's length does not depend on size or k … -/
theorem up_hT_len (size k : Int) : (lower2T Γp (eTyUp size k) []).2.length = (lower2T Γp (eTyUp 0 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem up_hT (size k : Int) : (lower2T Γp (eTyUp size k) []).2.length < 2 ^ 64 := by
  rw [up_hT_len]; decide

/-- PS2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (from first). -/
theorem up_good (fr ua : Int) : Good [.const (.cap fr), .const (.cap ua)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem up_hlen (fr ua : Int) : ([.const (.cap fr), .const (.cap ua)] : List Atom₂).length = Γp.length := rfl

set_option maxRecDepth 200000 in
/-- PS2: S2B's source instance and the L2 proofs' `eUv'` differ only in annotations. -/
theorem up_link (size k fr ua : Int) :
    raiseT (lowerT (instL 0 [.const (.cap ua), .const (.cap fr)] (eTyUp size k))) = UP.eUp' ua size fr k := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.up_ok2
#print axioms Brownfield.S2BS.ctlUp_ok2_big
#print axioms Brownfield.S2BS.up_hT
#print axioms Brownfield.S2BS.up_good
#print axioms Brownfield.S2BS.up_hlen
#print axioms Brownfield.S2BS.up_link
