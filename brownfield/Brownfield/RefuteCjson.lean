/-
  row 919 stage R (PREDICTIONS-CJSON-0A-R; PRICE-CJSON): cJSON_Minify v1.7.10 REFUTED in the term, at both of its CVEs, by RefuteDnExpand's route over T's hardened term
  (CjsonJProbe's `e_cj`). Its closed instance puts the capability of json's one region for the context's one slot. From the buffer of a string that ends in a backslash
  (CVE-2019-11834), and from that of a comment that is not closed (CVE-2019-11835), the term's S1 run STICKS at the load of the first cell behind the buffer (kernel evaluation, fuel
  4000); by `refute_of_stuck_e` no triple holds from there, whatever the postcondition. The buffer is built from the empty store by L2's own operations (RefuteUnescW's `regB`); the
  precondition and well-formedness are DERIVED. The strings are generated (CjsonWit.lean, from the native tables).
  Two controls finish, and what they leave in the buffer is CjsonSpec's `buffer`, cell for cell: the first place where the SPEC and the term meet in Lean, at two strings.
  DECLARED (--void-ret): the term returns 0 where the C returns nothing.
-/
import Brownfield.RefuteUnescW
import Brownfield.CjsonJProbe
import Brownfield.CjsonWit
import Brownfield.CjsonSpec

namespace Brownfield.CJR
open VIRC VIRL1 VIRL2
open Brownfield.SR (idx)
open Brownfield.SRW (regB regB_spec byteAt updP verdict stuckB_of_verdict)
open Brownfield.NDJ (refute_of_stuck_e)
open Brownfield.CJ (e_cj)
open Brownfield.CJW

/-! ## The one region and its precondition -/

/-- The store: json's buffer at 0, allocated, then written. -/
def wst1 (json : List Int) : Store := regB json 0 Store.empty

/-- The precondition: one region that holds exactly the buffer's cells. -/
def P1 (json : List Int) : Assn := RegionAt 0 json.length (byteAt 0 json)

/-- The precondition at `wst1`, from L2's op triples. -/
theorem pre1 (json : List Int) (hL : 0 < json.length) (hp : Store.nextBase Store.empty = 0)
    (hb : ∀ iv ∈ idx 0 json, 0 ≤ iv.1 ∧ iv.1 < (json.length : Int))
    (hc : ∀ i < json.length, updP 0 (fun _ => 0) (idx 0 json) (0 + i) = byteAt 0 json (0 + i)) :
    P1 json (wst1 json) ∧ Store.WF (wst1 json) := by
  unfold P1 wst1
  obtain ⟨h, w⟩ := regB_spec json 0 Assn.emp Store.empty hL hp hb hc rfl wf_empty
  exact ⟨sep_emp_inv (sep_comm h), w⟩

theorem preD1 : P1 jsonD1 (wst1 jsonD1) ∧ Store.WF (wst1 jsonD1) :=
  pre1 _ (by decide) (by decide +kernel) (by decide) (by decide)

theorem preD2 : P1 jsonD2 (wst1 jsonD2) ∧ Store.WF (wst1 jsonD2) :=
  pre1 _ (by decide) (by decide +kernel) (by decide) (by decide)

/-! ## The witnesses are the SPEC's: each buffer is its string and a NUL, and the SPEC says `none` of the two that are not closed -/

theorem json_of : jsonD1 = sD1.map Int.ofNat ++ [0] ∧ jsonD2 = sD2.map Int.ofNat ++ [0] ∧ jsonD3 = sD3.map Int.ofNat ++ [0] ∧
    jsonD4 = sD4.map Int.ofNat ++ [0] := by decide

theorem spec_none : CJM.minify sD1 = none ∧ CJM.minify sD2 = none := by decide +kernel

/-! ## The closed instance and its S1 runs -/

/-- The CLOSED instance: the context's one slot is the capability of the region at 0. -/
def eJ : Tm₂ := e_cj.subst 0 (.const (.cap 0) : Atom₂)

theorem frag_J : Fragment.ok eJ = true := by decide +kernel

/-- What a finished run leaves in the first n cells of the region at 0; `none` if the run has not finished. -/
def endCells (n : Nat) (s : St × Store) : Option (List (Option Int)) :=
  match s.1 with
  | .done _ => some ((List.range n).map fun i => s.2.H.lookup (Int.ofNat i))
  | _ => none

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- CVE-2019-11834, `"\`: STUCK at the load of cell 3 of a buffer of 3 (T: step 570, the same cell; the C: a read at 3). -/
theorem v_D1 : verdict (runIR 4000 (.run (lowerT eJ) [] [], wst1 jsonD1)) = (true, false, some (0, 3)) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- CVE-2019-11835, an open comment: STUCK at the load of cell 3 of a buffer of 3, the probe of a pointer that is two behind the last cell (T: step 696, the same cell; the C reads at 4). -/
theorem v_D2 : verdict (runIR 4000 (.run (lowerT eJ) [] [], wst1 jsonD2)) = (true, false, some (0, 3)) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- A control, `{"a" : 1}`: the run finishes, and the 10 cells are the SPEC's buffer (T: done at step 3521). -/
theorem v_D3 : endCells 10 (runIR 8000 (.run (lowerT eJ) [] [], wst1 jsonD3)) = (CJM.buffer sD3).map (·.map fun b => some (Int.ofNat b)) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- A control, the three bytes that the C takes as a closed comment: the run finishes, and the 4 cells are the SPEC's buffer (T: done at step 986). -/
theorem v_D4 : endCells 4 (runIR 4000 (.run (lowerT eJ) [] [], wst1 jsonD4)) = (CJM.buffer sD4).map (·.map fun b => some (Int.ofNat b)) := by decide +kernel

/-! ## The refutations -/

/-- CVE-2019-11834 in the term: from the buffer of `"\`, no postcondition is provable for cJSON_Minify v1.7.10. -/
theorem refuted_D1 (Q : Atom₂ → Assn) : ¬ Triple (P1 jsonD1) eJ Q :=
  refute_of_stuck_e _ _ _ frag_J preD1.1 preD1.2 4000 (stuckB_of_verdict v_D1) Q

/-- CVE-2019-11835 in the term: from the buffer of a comment that is not closed, no postcondition is provable for cJSON_Minify v1.7.10. -/
theorem refuted_D2 (Q : Atom₂ → Assn) : ¬ Triple (P1 jsonD2) eJ Q :=
  refute_of_stuck_e _ _ _ frag_J preD2.1 preD2.2 4000 (stuckB_of_verdict v_D2) Q

end Brownfield.CJR

#print axioms Brownfield.CJR.preD1
#print axioms Brownfield.CJR.preD2
#print axioms Brownfield.CJR.json_of
#print axioms Brownfield.CJR.spec_none
#print axioms Brownfield.CJR.frag_J
#print axioms Brownfield.CJR.v_D1
#print axioms Brownfield.CJR.v_D2
#print axioms Brownfield.CJR.v_D3
#print axioms Brownfield.CJR.v_D4
#print axioms Brownfield.CJR.refuted_D1
#print axioms Brownfield.CJR.refuted_D2
