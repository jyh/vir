/-
  [row 748 adler stages 1-3, PREDICTIONS-HARDENED-AJ-1: DERIVED from StaticsAv.lean by token renames for the HARDENED (`--cap-var --poison-join`) term]
  STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS AS1, AS2): the static premises of S2B's `compile_refines_noovf` for
  adler32_z's typed term `eTyAj` (stage 1), and its link to the term the L2 proofs are about (`AVJ.eAvj'`, stage 0b). row 586's StaticsUv,
  re-aimed by tools/mk_s2_av.py: the same two `ofInt .w64` binds (adler, len), and ONE cap, Γ₀ = [CAP_buf].
-/
import Brownfield.S2B.TypedAvj
import Brownfield.S2B.ComposeT
import Brownfield.GreenAdlerCvJ
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its two `ofInt .w64` binds. It names no adler or len. -/
def avjBody : Tm₂ :=
  match eTyAj 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ b) => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem avjBody_ok2 : Tm.ok2 avjBody = true := by rfl

set_option maxRecDepth 200000 in
/-- AS1: S2's constant-range test holds when adler and len are in range. -/
theorem avj_ok2 (adler len : Int) (h1 : inRange adler = true) (h2 : inRange len = true) : Tm.ok2 (eTyAj adler len) = true := by
  show ((inRange adler && true) && ((inRange len && true) && Tm.ok2 avjBody)) = true
  rw [h1, h2, avjBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- AS1's control: an adler out of range fails it. -/
theorem ctlAj_ok2_big : Tm.ok2 (eTyAj (2 ^ 63) 0) = false := by rfl

set_option maxRecDepth 200000 in
/-- AS2: the table's length does not depend on adler or len … -/
theorem avj_hT_len (adler len : Int) : (lower2T Γaj (eTyAj adler len) []).2.length = (lower2T Γaj (eTyAj 0 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem avj_hT (adler len : Int) : (lower2T Γaj (eTyAj adler len) []).2.length < 2 ^ 64 := by
  rw [avj_hT_len]; decide

/-- AS2: the one cap is a good value, for Γ₀'s one slot. -/
theorem avj_good (b : Int) : Good [.const (.cap b)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem avj_hlen (b : Int) : ([.const (.cap b)] : List Atom₂).length = Γaj.length := rfl

set_option maxRecDepth 200000 in
/-- AS2: S2B's source instance and the L2 proofs' `eAvj'` differ only in annotations. -/
theorem avj_link (adler len b : Int) :
    raiseT (lowerT (instL 0 [.const (.cap b)] (eTyAj adler len))) = AVJ.eAvj' adler b len := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.avj_ok2
#print axioms Brownfield.S2BS.ctlAj_ok2_big
#print axioms Brownfield.S2BS.avj_hT
#print axioms Brownfield.S2BS.avj_good
#print axioms Brownfield.S2BS.avj_hlen
#print axioms Brownfield.S2BS.avj_link
