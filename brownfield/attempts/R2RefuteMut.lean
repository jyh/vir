/- STATUS-vir row 514, RED FIRST (PREDICTIONS-R2-DUAL R2e). Not part of the library. This is the dual's exact shape, in both modes,
   with the PLANT replaced by the GREEN program (sum_copy at n = 17, L = 17). Declared in this header BEFORE its build (bf-047):
   - The step bound is 700 in both modes. It comes from T's reference interpreter on the row's input: n = 17, src a 17-cell
     region of 0s at base 0, the store that `alloc 17` makes from the empty store (`wstore17`).
     - Int mode: plant_R2 sticks at step 469 (store index fault p=17 i=16), the spike's 469 reproduced; sum_copy is done with 0 at
       step 474.
     - Layer mode: plant_R2 sticks at step 590 (the same fault); sum_copy is done with bits 32 0 at step 589.
   - The red: EXACTLY TWO errors, one per mode, at `r2w0Mut`'s and `r2w0MutL`'s `decide`, each evaluating the proposition to FALSE
     (the green run does not stick). The controls `greenW17` and `greenW17L` hold in the same file. -/
import Brownfield.TLRefute

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- The store `alloc 17` makes from the empty store. -/
def wstore17M : Store :=
  ⟨Store.fill (Store.empty ⊎ Store.empty).H 0 0 17, (Store.empty ⊎ Store.empty).R.insert 0 17⟩

theorem opStep_alloc_empty17M :
    opStep .alloc [.const (.int 17)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), wstore17M) := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem greenW17 : doneInt (runIR 700 (.run (t_sumcopy 0 17) [] [], wstore17M)) 0 = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem greenW17L : doneB32L (runIR 700 (.run (tl_sum_copy 0 17) [] [], wstore17M)) 0 = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2w0Mut : stuckB (runIR 700 (.run (t_sumcopy 0 17) [] [], wstore17M)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2w0MutL : stuckB (runIR 700 (.run (tl_sum_copy 0 17) [] [], wstore17M)) = true := by
  decide

theorem r2_refutedMut (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 17 (fun _ => 0)) (eSum 0 17) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 17 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc_empty17M] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (eSum 0 17) (frag_sum 0 17) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [lift_sum, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 700 (.run (t_sumcopy 0 17) [] [], wstore17M)
  obtain ⟨hst, hnd⟩ := stuckB_spec r2w0Mut
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

theorem r2_refutedMutL (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 17 (fun _ => 0)) (raiseT (tl_sum_copy 0 17)) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 17 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc_empty17M] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (raiseT (tl_sum_copy 0 17)) (tl_frag_sum_copy 0 17) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [tl_lift_sum_copy, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 700 (.run (tl_sum_copy 0 17) [] [], wstore17M)
  obtain ⟨hst, hnd⟩ := stuckB_spec r2w0MutL
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

end Brownfield

#print axioms Brownfield.greenW17
#print axioms Brownfield.greenW17L
#print axioms Brownfield.r2_refutedMut
#print axioms Brownfield.r2_refutedMutL
