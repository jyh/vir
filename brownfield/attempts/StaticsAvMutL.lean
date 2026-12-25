/-
  STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS AS1, AS2): the static premises of S2B's `compile_refines_noovf` for
  adler32_z's typed term `eTyA` (stage 1), and its link to the term the L2 proofs are about (`AV.eAv'`, stage 0b). row 586's StaticsUv,
  re-aimed by tools/mk_s2_av.py: the same two `ofInt .w64` binds (adler, len), and ONE cap, Γ₀ = [CAP_buf].
-/
import Brownfield.S2B.TypedAv
import Brownfield.S2B.ComposeT
import Brownfield.GreenAdlerCv
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- The typed term under its two `ofInt .w64` binds. It names no adler or len. -/
def avBody : Tm₂ :=
  match eTyA 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ b) => b
  | _ => .ret (.const .unit)

set_option maxRecDepth 200000 in
theorem avBody_ok2 : Tm.ok2 avBody = true := by rfl

set_option maxRecDepth 200000 in
/-- AS1: S2's constant-range test holds when adler and len are in range. -/
theorem av_ok2 (adler len : Int) (h1 : inRange adler = true) (h2 : inRange len = true) : Tm.ok2 (eTyA adler len) = true := by
  show ((inRange adler && true) && ((inRange len && true) && Tm.ok2 avBody)) = true
  rw [h1, h2, avBody_ok2]; rfl

set_option maxRecDepth 200000 in
/-- AS1's control: an adler out of range fails it. -/
theorem ctlA_ok2_big : Tm.ok2 (eTyA (2 ^ 63) 0) = false := by rfl

set_option maxRecDepth 200000 in
/-- AS2: the table's length does not depend on adler or len … -/
theorem av_hT_len (adler len : Int) : (lower2T Γa (eTyA adler len) []).2.length = (lower2T Γa (eTyA 0 0) []).2.length := rfl

set_option maxRecDepth 200000 in
/-- … and the closed one is in bound. -/
theorem av_hT (adler len : Int) : (lower2T Γa (eTyA adler len) []).2.length < 2 ^ 64 := by
  rw [av_hT_len]; decide

/-- AS2: the one cap is a good value, for Γ₀'s one slot. -/
theorem av_good (b : Int) : Good [.const (.cap b)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem av_hlen (b : Int) : ([.const (.cap b)] : List Atom₂).length = Γa.length := rfl

set_option maxRecDepth 200000 in
/-- AS2: S2B's source instance and the L2 proofs' `eAv'` differ only in annotations. -/
theorem av_link (adler len b : Int) :
    raiseT (lowerT (instL 0 [.const (.cap (b + 1))] (eTyA adler len))) = AV.eAv' adler b len := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.av_ok2
#print axioms Brownfield.S2BS.ctlA_ok2_big
#print axioms Brownfield.S2BS.av_hT
#print axioms Brownfield.S2BS.av_good
#print axioms Brownfield.S2BS.av_hlen
#print axioms Brownfield.S2BS.av_link
