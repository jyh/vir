/-
  [row 738 fixed-writer stages 1+2, PREDICTIONS-HARDENED-FJ-4: DERIVED from StaticsFv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) writer]
  STATUS-vir row 722 cares_encode_fixed stage 2 (PREDICTIONS-CARES-ENCODE-FIXED-STATICS FS1, FS2): the static premises of S2B's
  `compile_refines_noovf` for c-ares 1.12.0's writer's typed term `eTyFj` (stage 1), and its link to the term the L2 proofs are
  about (`FJ.eFj'`, stage 0b). This row's StaticsKv, re-aimed by tools/mk_cares_encode_fixed_s2.py: NO parameters, TWO caps,
  Γ₀ = [CAP_name, CAP_q0] (name first). The proof text is StaticsKv's, with p1's two-cap `rcases`.
-/
import Brownfield.S2B.TypedFj
import Brownfield.S2B.ComposeT
import Brownfield.GreenCaresFixedCvJ
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- FS1: S2's constant-range test holds. Every constant is T's own (the term has no parameter), so no range hypothesis is
  needed, and StaticsAv's out-of-range control has no analogue. -/
theorem fj_ok2 : Tm.ok2 eTyFj = true := by rfl

set_option maxRecDepth 200000 in
/-- FS2: the table is in bound (the term is closed, so there is no length to equate across parameters). -/
theorem fj_hT : (lower2T Γfj eTyFj []).2.length < 2 ^ 64 := by decide

/-- FS2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (name first). -/
theorem fj_good (name q0 : Int) : Good [.const (.cap name), .const (.cap q0)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem fj_hlen (name q0 : Int) : ([.const (.cap name), .const (.cap q0)] : List Atom₂).length = Γfj.length := rfl

set_option maxRecDepth 200000 in
/-- FS2: S2B's source instance and the L2 proofs' `eFj'` differ only in annotations. -/
theorem fj_link (name q0 : Int) :
    raiseT (lowerT (instL 0 [.const (.cap name), .const (.cap q0)] eTyFj)) = FJ.eFj' q0 name := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.fj_ok2
#print axioms Brownfield.S2BS.fj_hT
#print axioms Brownfield.S2BS.fj_good
#print axioms Brownfield.S2BS.fj_hlen
#print axioms Brownfield.S2BS.fj_link
