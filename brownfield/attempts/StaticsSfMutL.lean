/-
  STATUS-vir row 594 stage 2 (PREDICTIONS-SUMCOPY-STATICS SF1, SF2): the static premises of S2B's `compile_refines_noovf` for
  sum_copy's typed frame-cap term `eTyF` (stage 1), and its link to the term the L2 proof is about (`SF.eSf'`, stage 0b).
  strlcpy's StaticsSv, re-aimed: one `ofInt .w32` bind (n), and Γ₀ = [CAP_buf, CAP_src] (the frame first).
-/
import Brownfield.S2B.TypedSf
import Brownfield.S2B.ComposeT
import Brownfield.GreenSumCopyFcv
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its one `ofInt .w32` bind. It names no n. -/
def sfBody : Tm₂ :=
  match eTyF 0 with
  | .letOp _ _ _ b => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem sfBody_ok2 : Tm.ok2 sfBody = true := by rfl

set_option maxRecDepth 200000 in
/-- SF1: S2's constant-range test holds when n is in range. -/
theorem sf_ok2 (n : Int) (h1 : inRange n = true) : Tm.ok2 (eTyF n) = true := by
  show ((inRange n && true) && Tm.ok2 sfBody) = true
  rw [h1, sfBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- SF1's control: an n out of range fails it. -/
theorem ctlF_ok2_big : Tm.ok2 (eTyF (2 ^ 63)) = false := by rfl

set_option maxRecDepth 200000 in
/-- SF2: the table's length does not depend on n … -/
theorem sf_hT_len (n : Int) : (lower2T Γf (eTyF n) []).2.length = (lower2T Γf (eTyF 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem sf_hT (n : Int) : (lower2T Γf (eTyF n) []).2.length < 2 ^ 64 := by
  rw [sf_hT_len]; decide

/-- SF2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (the frame first). -/
theorem sf_good (pb p : Int) : Good [.const (.cap pb), .const (.cap p)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem sf_hlen (pb p : Int) : ([.const (.cap pb), .const (.cap p)] : List Atom₂).length = Γf.length := rfl

set_option maxRecDepth 200000 in
/-- SF2: S2B's source instance and the L2 proof's `eSf'` differ only in annotations. -/
theorem sf_link (n pb p : Int) :
    raiseT (lowerT (instL 0 [.const (.cap p), .const (.cap pb)] (eTyF n))) = SF.eSf' pb p n := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.sf_ok2
#print axioms Brownfield.S2BS.ctlF_ok2_big
#print axioms Brownfield.S2BS.sf_hT
#print axioms Brownfield.S2BS.sf_good
#print axioms Brownfield.S2BS.sf_hlen
#print axioms Brownfield.S2BS.sf_link
