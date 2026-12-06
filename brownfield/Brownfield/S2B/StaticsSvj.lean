/-
  [row 746 strlcpy stages 1-3, PREDICTIONS-HARDENED-LJ-1: DERIVED from StaticsSv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) term]
  STATUS-vir row 585 stage 2 (PREDICTIONS-STRLCPY-STATICS SS1, SS2): the static premises of S2B's `compile_refines_noovf` for
  strlcpy's typed term `eTySj` (stage 1), and its link to the term the L2 proofs are about (`SVJ.eSvj'`, stage 0b). crc32's
  StaticsCv, re-aimed: one `ofInt .w64` bind (dsize) instead of two, and Γ₀ = [CAP_src, CAP_dst].
-/
import Brownfield.S2B.TypedSvj
import Brownfield.S2B.ComposeT
import Brownfield.GreenStrlcpyCvJ1
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its one `ofInt .w64` bind. It names no dsize. -/
def svjBody : Tm₂ :=
  match eTySj 0 with
  | .letOp _ _ _ b => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem svjBody_ok2 : Tm.ok2 svjBody = true := by rfl

set_option maxRecDepth 200000 in
/-- SS1: S2's constant-range test holds when dsize is in range. -/
theorem svj_ok2 (dsize : Int) (h1 : inRange dsize = true) : Tm.ok2 (eTySj dsize) = true := by
  show ((inRange dsize && true) && Tm.ok2 svjBody) = true
  rw [h1, svjBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- SS1's control: a dsize out of range fails it. -/
theorem ctlSj_ok2_big : Tm.ok2 (eTySj (2 ^ 63)) = false := by rfl

set_option maxRecDepth 200000 in
/-- SS2: the table's length does not depend on dsize … -/
theorem svj_hT_len (dsize : Int) : (lower2T Γsj (eTySj dsize) []).2.length = (lower2T Γsj (eTySj 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem svj_hT (dsize : Int) : (lower2T Γsj (eTySj dsize) []).2.length < 2 ^ 64 := by
  rw [svj_hT_len]; decide

/-- SS2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (src first). -/
theorem svj_good (s d : Int) : Good [.const (.cap s), .const (.cap d)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem svj_hlen (s d : Int) : ([.const (.cap s), .const (.cap d)] : List Atom₂).length = Γsj.length := rfl

set_option maxRecDepth 200000 in
/-- SS2: S2B's source instance and the L2 proofs' `eSvj'` differ only in annotations. -/
theorem svj_link (dsize s d : Int) :
    raiseT (lowerT (instL 0 [.const (.cap s), .const (.cap d)] (eTySj dsize))) = SVJ.eSvj' d s dsize := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.svj_ok2
#print axioms Brownfield.S2BS.ctlSj_ok2_big
#print axioms Brownfield.S2BS.svj_hT
#print axioms Brownfield.S2BS.svj_good
#print axioms Brownfield.S2BS.svj_hlen
#print axioms Brownfield.S2BS.svj_link
