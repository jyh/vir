/-
  STATUS-vir row 585 stage 2 (PREDICTIONS-STRLCPY-STATICS SS1, SS2): the static premises of S2B's `compile_refines_noovf` for
  strlcpy's typed term `eTyS` (stage 1), and its link to the term the L2 proofs are about (`SV.eSv'`, stage 0b). crc32's
  StaticsCv, re-aimed: one `ofInt .w64` bind (dsize) instead of two, and Γ₀ = [CAP_src, CAP_dst].
-/
import Brownfield.S2B.TypedSv
import Brownfield.S2B.ComposeT
import Brownfield.GreenStrlcpyCv1
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its one `ofInt .w64` bind. It names no dsize. -/
def svBody : Tm₂ :=
  match eTyS 0 with
  | .letOp _ _ _ b => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem svBody_ok2 : Tm.ok2 svBody = true := by rfl

set_option maxRecDepth 200000 in
/-- SS1: S2's constant-range test holds when dsize is in range. -/
theorem sv_ok2 (dsize : Int) (h1 : inRange dsize = true) : Tm.ok2 (eTyS dsize) = true := by
  show ((inRange dsize && true) && Tm.ok2 svBody) = true
  rw [h1, svBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- SS1's control: a dsize out of range fails it. -/
theorem ctlS_ok2_big : Tm.ok2 (eTyS (2 ^ 63)) = false := by rfl

set_option maxRecDepth 200000 in
/-- SS2: the table's length does not depend on dsize … -/
theorem sv_hT_len (dsize : Int) : (lower2T Γs (eTyS dsize) []).2.length = (lower2T Γs (eTyS 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem sv_hT (dsize : Int) : (lower2T Γs (eTyS dsize) []).2.length < 2 ^ 64 := by
  rw [sv_hT_len]; decide

/-- SS2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (src first). -/
theorem sv_good (s d : Int) : Good [.const (.cap s), .const (.cap d)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem sv_hlen (s d : Int) : ([.const (.cap s), .const (.cap d)] : List Atom₂).length = Γs.length := rfl

set_option maxRecDepth 200000 in
/-- SS2: S2B's source instance and the L2 proofs' `eSv'` differ only in annotations. -/
theorem sv_link (dsize s d : Int) :
    raiseT (lowerT (instL 0 [.const (.cap s), .const (.cap d)] (eTyS dsize))) = SV.eSv' d s dsize := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.sv_ok2
#print axioms Brownfield.S2BS.ctlS_ok2_big
#print axioms Brownfield.S2BS.sv_hT
#print axioms Brownfield.S2BS.sv_good
#print axioms Brownfield.S2BS.sv_hlen
#print axioms Brownfield.S2BS.sv_link
