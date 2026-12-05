/-
  [row 735 stages 1+2, PREDICTIONS-HARDENED-KJ-1: DERIVED from StaticsKv.lean by ordered renames for the HARDENED (`--poison-join`) count]
  STATUS-vir row 722 cares_count stage 2 (PREDICTIONS-CARES-COUNT-STATICS KS1, KS2): the static premises of S2B's
  `compile_refines_noovf` for cares_count's typed term `eTyKj` (stage 1), and its link to the term the L2 proofs are about
  (`KJ.eKj'`, stage 0b). This row's StaticsZv (the size function), re-aimed by tools/mk_cares_count_s2.py: NO parameters, ONE cap,
  Γ₀ = [CAP_name]. The proof text is StaticsZv's.
-/
import Brownfield.S2B.TypedKj
import Brownfield.S2B.ComposeT
import Brownfield.GreenCaresCountCvJ
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- KS1: S2's constant-range test holds. Every constant is T's own (the term has no parameter), so no range hypothesis is
  needed, and StaticsAv's out-of-range control has no analogue. -/
theorem kj_ok2 : Tm.ok2 eTyKj = true := by rfl

set_option maxRecDepth 200000 in
/-- KS2: the table is in bound (the term is closed, so there is no length to equate across parameters). -/
theorem kj_hT : (lower2T Γkj eTyKj []).2.length < 2 ^ 64 := by decide

/-- KS2: the one cap is a good value, for Γ₀'s one slot. -/
theorem kj_good (name : Int) : Good [.const (.cap name)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem kj_hlen (name : Int) : ([.const (.cap name)] : List Atom₂).length = Γkj.length := rfl

set_option maxRecDepth 200000 in
/-- KS2: S2B's source instance and the L2 proofs' `eKj'` differ only in annotations. -/
theorem kj_link (name : Int) :
    raiseT (lowerT (instL 0 [.const (.cap name)] eTyKj)) = KJ.eKj' name := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.kj_ok2
#print axioms Brownfield.S2BS.kj_hT
#print axioms Brownfield.S2BS.kj_good
#print axioms Brownfield.S2BS.kj_hlen
#print axioms Brownfield.S2BS.kj_link
