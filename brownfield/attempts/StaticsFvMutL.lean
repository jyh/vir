/-
  STATUS-vir row 722 cares_encode_fixed stage 2 (PREDICTIONS-CARES-ENCODE-FIXED-STATICS FS1, FS2): the static premises of S2B's
  `compile_refines_noovf` for c-ares 1.12.0's writer's typed term `eTyE` (stage 1), and its link to the term the L2 proofs are
  about (`FV.eFv'`, stage 0b). This row's StaticsKv, re-aimed by tools/mk_cares_encode_fixed_s2.py: NO parameters, TWO caps,
  Γ₀ = [CAP_name, CAP_q0] (name first). The proof text is StaticsKv's, with p1's two-cap `rcases`.
-/
import Brownfield.S2B.TypedFv
import Brownfield.S2B.ComposeT
import Brownfield.GreenCaresFixedCv
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- FS1: S2's constant-range test holds. Every constant is T's own (the term has no parameter), so no range hypothesis is
  needed, and StaticsAv's out-of-range control has no analogue. -/
theorem fv_ok2 : Tm.ok2 eTyE = true := by rfl

set_option maxRecDepth 200000 in
/-- FS2: the table is in bound (the term is closed, so there is no length to equate across parameters). -/
theorem fv_hT : (lower2T Γe eTyE []).2.length < 2 ^ 64 := by decide

/-- FS2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (name first). -/
theorem fv_good (name q0 : Int) : Good [.const (.cap name), .const (.cap q0)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem fv_hlen (name q0 : Int) : ([.const (.cap name), .const (.cap q0)] : List Atom₂).length = Γe.length := rfl

set_option maxRecDepth 200000 in
/-- FS2: S2B's source instance and the L2 proofs' `eFv'` differ only in annotations. -/
theorem fv_link (name q0 : Int) :
    raiseT (lowerT (instL 0 [.const (.cap q0), .const (.cap name)] eTyE)) = FV.eFv' q0 name := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.fv_ok2
#print axioms Brownfield.S2BS.fv_hT
#print axioms Brownfield.S2BS.fv_good
#print axioms Brownfield.S2BS.fv_hlen
#print axioms Brownfield.S2BS.fv_link
