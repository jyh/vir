/-
  [row 738 1.11.0-writer stages 1+2, PREDICTIONS-HARDENED-EJ-3: DERIVED from StaticsEv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) writer]
  STATUS-vir row 722 cares_encode stage 2 (PREDICTIONS-CARES-ENCODE-STATICS WS1, WS2): the static premises of S2B's
  `compile_refines_noovf` for c-ares 1.11.0's VULNERABLE writer's typed term `eTyWj` (stage 1), and its link to the term the L2
  proofs are about (`EJ.eEj'`, stage 0b). This row's StaticsFv (the 1.12.0 writer), re-aimed by tools/mk_cares_encode_s2.py: NO
  parameters, TWO caps, Γ₀ = [CAP_name, CAP_q0] (name first). The proof text is StaticsFv's.
-/
import Brownfield.S2B.TypedEj
import Brownfield.S2B.ComposeT
import Brownfield.GreenCaresEncCvJ
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- WS1: S2's constant-range test holds. Every constant is T's own (the term has no parameter), so no range hypothesis is
  needed, and StaticsAv's out-of-range control has no analogue. -/
theorem wj_ok2 : Tm.ok2 eTyWj = true := by rfl

set_option maxRecDepth 200000 in
/-- WS2: the table is in bound (the term is closed, so there is no length to equate across parameters). -/
theorem wj_hT : (lower2T Γwj eTyWj []).2.length < 2 ^ 64 := by decide

/-- WS2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (name first). -/
theorem wj_good (name q0 : Int) : Good [.const (.cap name), .const (.cap q0)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem wj_hlen (name q0 : Int) : ([.const (.cap name), .const (.cap q0)] : List Atom₂).length = Γwj.length := rfl

set_option maxRecDepth 200000 in
/-- WS2: S2B's source instance and the L2 proofs' `eEj'` differ only in annotations. -/
theorem wj_link (name q0 : Int) :
    raiseT (lowerT (instL 0 [.const (.cap name), .const (.cap q0)] eTyWj)) = EJ.eEj' q0 name := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.wj_ok2
#print axioms Brownfield.S2BS.wj_hT
#print axioms Brownfield.S2BS.wj_good
#print axioms Brownfield.S2BS.wj_hlen
#print axioms Brownfield.S2BS.wj_link
