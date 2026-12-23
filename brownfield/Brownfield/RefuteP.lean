/-
  BROWNFIELD, STATUS-vir row 479: the plants under T's `--poison` mode (GreenP.lean has sum_copy). For the poisoned terms:
  `r1_witnessP` and `r2_witnessP` (each S1 run sticks, at the same access as without poison), the controls `green_same_inputP` and
  `green_r2_inputP` (the poisoned green term on the same inputs finishes with 112), and `r1_refutedP` (under green's contract, the
  poisoned plant_R1 has NO triple, for any postcondition). So poison removes no fault from the frozen object's red arms.
  The step bound 600 was stated BEFORE these runs, from the reference interpreter's counts under poison (R1 516, R2 518, the green
  controls 519 and 522; the plain runs read 468, 469, 471 and 474).
-/
import Brownfield.Refute
import Brownfield.GreenP
import Brownfield.T_plant_R1_P
import Brownfield.T_plant_R2_P

namespace Brownfield
open VIRC VIRL1 VIRL2

def eR1P (p n : Int) : Tm₂ := raiseT (t_plantR1P p n)
theorem lift_R1P (p n : Int) : lowerT (eR1P p n) = t_plantR1P p n := rfl
theorem frag_R1P (p n : Int) : Fragment.ok (eR1P p n) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r1_witnessP :
    stuckB (runIR 600 (.run (t_plantR1P 0 16) [] [], srcStore 16 7)) = true ∧
    stuckAtLoad16 (runIR 600 (.run (t_plantR1P 0 16) [] [], srcStore 16 7)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem green_same_inputP : doneInt (runIR 600 (.run (t_sumcopyP 0 16) [] [], srcStore 16 7)) 112 = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r2_witnessP :
    stuckB (runIR 600 (.run (t_plantR2P 0 17) [] [], srcStore 17 7)) = true ∧
    stuckAtStore17_16 (runIR 600 (.run (t_plantR2P 0 17) [] [], srcStore 17 7)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem green_r2_inputP : doneInt (runIR 600 (.run (t_sumcopyP 0 17) [] [], srcStore 17 7)) 112 = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem r1w0P : stuckB (runIR 600 (.run (t_plantR1P 0 16) [] [], wstore)) = true := by
  decide

/-- Row 479: under green's contract (a 16-cell src of 0s, n = 16), the POISONED plant_R1 has NO triple, whatever the postcondition. -/
theorem r1_refutedP (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 16 (fun _ => 0)) (eR1P 0 16) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 16 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc_empty] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (eR1P 0 16) (frag_R1P 0 16) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [lift_R1P, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 600 (.run (t_plantR1P 0 16) [] [], wstore)
  obtain ⟨hst, hnd⟩ := stuckB_spec r1w0P
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

end Brownfield

#print axioms Brownfield.r1_witnessP
#print axioms Brownfield.r2_witnessP
#print axioms Brownfield.r1_refutedP
