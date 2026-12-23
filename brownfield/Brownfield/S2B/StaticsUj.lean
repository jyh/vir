/-
  [row 745 D6 stages 1+2, PREDICTIONS-HARDENED-UJ-1: DERIVED from StaticsUv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS US1, US2): the static premises of S2B's `compile_refines_noovf` for
  D6's typed term `eTyUj` (stage 1), and its link to the term the L2 proofs are about (`UJ.eUj'`, stage 0b). strlcpy's StaticsSv,
  re-aimed: crc32's two `ofInt .w64` binds (size, k), and Γ₀ = [CAP_from, CAP_user_args].
-/
import Brownfield.S2B.TypedUj
import Brownfield.S2B.ComposeT
import Brownfield.GreenUnescD6CvJ
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its two `ofInt .w64` binds. It names no size or k. -/
def ujBody : Tm₂ :=
  match eTyUj 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ b) => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem ujBody_ok2 : Tm.ok2 ujBody = true := by rfl

set_option maxRecDepth 200000 in
/-- US1: S2's constant-range test holds when size and k are in range. -/
theorem uj_ok2 (size k : Int) (h1 : inRange size = true) (h2 : inRange k = true) : Tm.ok2 (eTyUj size k) = true := by
  show ((inRange size && true) && ((inRange k && true) && Tm.ok2 ujBody)) = true
  rw [h1, h2, ujBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- US1's control: a size out of range fails it. -/
theorem ctlUj_ok2_big : Tm.ok2 (eTyUj (2 ^ 63) 0) = false := by rfl

set_option maxRecDepth 200000 in
/-- US2: the table's length does not depend on size or k … -/
theorem uj_hT_len (size k : Int) : (lower2T Γuj (eTyUj size k) []).2.length = (lower2T Γuj (eTyUj 0 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem uj_hT (size k : Int) : (lower2T Γuj (eTyUj size k) []).2.length < 2 ^ 64 := by
  rw [uj_hT_len]; decide

/-- US2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (from first). -/
theorem uj_good (fr ua : Int) : Good [.const (.cap fr), .const (.cap ua)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem uj_hlen (fr ua : Int) : ([.const (.cap fr), .const (.cap ua)] : List Atom₂).length = Γuj.length := rfl

set_option maxRecDepth 200000 in
/-- US2: S2B's source instance and the L2 proofs' `eUj'` differ only in annotations. -/
theorem uj_link (size k fr ua : Int) :
    raiseT (lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUj size k))) = UJ.eUj' ua size fr k := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.uj_ok2
#print axioms Brownfield.S2BS.ctlUj_ok2_big
#print axioms Brownfield.S2BS.uj_hT
#print axioms Brownfield.S2BS.uj_good
#print axioms Brownfield.S2BS.uj_hlen
#print axioms Brownfield.S2BS.uj_link
