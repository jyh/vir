/-
  STATUS-vir row 722 stage 2 (PREDICTIONS-CARES-SIZE-STATICS ZS1, ZS2): the static premises of S2B's `compile_refines_noovf` for
  cares_size_fixed's typed term `eTyZ` (stage 1), and its link to the term the L2 proofs are about (`ZV.eZv'`, stage 0b). row 588's
  StaticsAv, re-aimed by hand for a term with NO parameters: nothing is bound before the fix, so there is no body to cut out and no
  range hypothesis; ONE cap, Γ₀ = [CAP_name]. The proof text is StaticsAv's.
-/
import Brownfield.S2B.TypedZv
import Brownfield.S2B.ComposeT
import Brownfield.GreenCaresSizeCvV
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- ZS1: S2's constant-range test holds. Every constant is T's own (the term has no parameter), so no range hypothesis is
  needed, and StaticsAv's out-of-range control has no analogue. -/
theorem zv_ok2 : Tm.ok2 eTyZ = true := by rfl

set_option maxRecDepth 200000 in
/-- ZS2: the table is in bound (the term is closed, so there is no length to equate across parameters). -/
theorem zv_hT : (lower2T Γz eTyZ []).2.length < 2 ^ 64 := by decide

/-- ZS2: the one cap is a good value, for Γ₀'s one slot. -/
theorem zv_good (name : Int) : Good [.const (.cap name)] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem zv_hlen (name : Int) : ([.const (.cap name)] : List Atom₂).length = Γz.length := rfl

set_option maxRecDepth 200000 in
/-- ZS2: S2B's source instance and the L2 proofs' `eZv'` differ only in annotations. -/
theorem zv_link (name : Int) :
    raiseT (lowerT (instL 0 [.const (.cap (name + 1))] eTyZ)) = ZV.eZv' name := rfl

end Brownfield.S2BS

#print axioms Brownfield.S2BS.zv_ok2
#print axioms Brownfield.S2BS.zv_hT
#print axioms Brownfield.S2BS.zv_good
#print axioms Brownfield.S2BS.zv_hlen
#print axioms Brownfield.S2BS.zv_link
