/-
  [row 734 stages 1+2, PREDICTIONS-HARDENED-ZV-1: DERIVED from StaticsZv.lean by exact renames for the HARDENED (`--poison-join`) term]
  STATUS-vir row 722 stage 2 (PREDICTIONS-CARES-SIZE-STATICS ZS1, ZS2): the static premises of S2B's `compile_refines_noovf` for
  cares_size_fixed's typed term `eTyJ` (stage 1), and its link to the term the L2 proofs are about (`ZJ.eZj'`, stage 0b). row 588's
  StaticsAv, re-aimed by hand for a term with NO parameters: nothing is bound before the fix, so there is no body to cut out and no
  range hypothesis; ONE cap, Γ₀ = [CAP_name]. The proof text is StaticsAv's.
-/
import Brownfield.S2B.TypedZj
import Brownfield.S2B.ComposeT
import Brownfield.GreenCaresSizeCvJ
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- ZS1: S2's constant-range test holds. Every constant is T's own (the term has no parameter), so no range hypothesis is
  needed, and StaticsAv's out-of-range control has no analogue. -/
theorem zj_ok2 : Tm.ok2 eTyJ = true := by rfl

set_option maxRecDepth 200000 in
/-- ZS2: the table is in bound (the term is closed, so there is no length to equate across parameters). -/
theorem zj_hT : (lower2T Γzj eTyJ []).2.length < 2 ^ 64 := by decide

/-- ZS2: the one cap is a good value, for Γ₀'s one slot. -/
theorem zj_good (name : Int) : Good [.const (.cap name)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem zj_hlen (name : Int) : ([.const (.cap name)] : List Atom₂).length = Γzj.length := rfl

set_option maxRecDepth 200000 in
/-- ZS2: S2B's source instance and the L2 proofs' `eZj'` differ only in annotations. -/
theorem zj_link (name : Int) :
    raiseT (lowerT (instL 0 [.const (.cap name)] eTyJ)) = ZJ.eZj' name := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.zj_ok2
#print axioms Brownfield.S2BS.zj_hT
#print axioms Brownfield.S2BS.zj_good
#print axioms Brownfield.S2BS.zj_hlen
#print axioms Brownfield.S2BS.zj_link
