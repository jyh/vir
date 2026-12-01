/- STATUS-vir row 513, G4 RED FIRST (PREDICTIONS-TL-GREEN G4). Not part of the library. This is the refutation's exact shape with
   the PLANT replaced by the GREEN layer program (tl_sum_copy, which greenL proves). Declared in this header BEFORE its build (bf-045):
   - The step bound is 700. It comes from T's reference interpreter in layer mode, on G4's input: n = 16, src a 16-cell region of
     0s at base 0, the store that `alloc 16` makes from the empty store. On that input plant_R1 sticks at step 585 (load index fault
     p=0 i=16), and sum_copy is done with bits 32 0 at step 586. Int mode on the same input reproduces the spike's 468.
   - The red: EXACTLY ONE error, at `r1w0Mut`'s `decide`, which evaluates the proposition to FALSE (the green run does not stick).
     The control `greenW0` holds in the same file. If the witness held here, the layer run would stick on the green program as well,
     and G4's refutation would say nothing about the plant. -/
import Brownfield.Refute
import Brownfield.TLLift

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- A run that finished with a `bits 32` whose signed value is k. -/
def doneB32 (s : St × Store) (k : Int) : Bool :=
  match s.1 with
  | .done (.const (.bits .w32 x)) => decide (x.toInt = k)
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem greenW0 : doneB32 (runIR 700 (.run (tl_sum_copy 0 16) [] [], wstore)) 0 = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r1w0Mut : stuckB (runIR 700 (.run (tl_sum_copy 0 16) [] [], wstore)) = true := by
  decide

theorem r1_refutedMut (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 16 (fun _ => 0)) (raiseT (tl_sum_copy 0 16)) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 16 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc_empty] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (raiseT (tl_sum_copy 0 16)) (tl_frag_sum_copy 0 16) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [tl_lift_sum_copy, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 700 (.run (tl_sum_copy 0 16) [] [], wstore)
  obtain ⟨hst, hnd⟩ := stuckB_spec r1w0Mut
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

end Brownfield

#print axioms Brownfield.greenW0
#print axioms Brownfield.r1_refutedMut
