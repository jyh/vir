/-
  STATUS-vir row 530, AD6 (PREDICTIONS-ADLER-TRIPLE): the RED, by BF6's route (Refute.lean). At len = L + 1 the safety triple is
  FALSE: with a 15-cell region of 0s at buf = 0 and len = 16, adler32_z takes the tail-16 path, and its 16th load (offset 15) is
  outside the region. `alloc_axiom` on the empty store gives the region; a triple would give, through `s1_nostick`, that the S1 run
  of T's own term never sticks outside `done`; `adw`, by kernel evaluation, shows that it does.
-/
import Brownfield.Refute
import Brownfield.GreenAdler

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- The store `alloc 15` makes from the empty store. -/
def wstore15 : Store :=
  ⟨Store.fill (Store.empty ⊎ Store.empty).H 0 0 15, (Store.empty ⊎ Store.empty).R.insert 0 15⟩

theorem opStep_alloc15 :
    opStep .alloc [.const (.int 15)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), wstore15) := rfl

theorem lift_adler (a b len : Int) : lowerT (eAdler a b len) = tl_adler a b len := rfl
theorem frag_adler (a b len : Int) : Fragment.ok (eAdler a b len) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The witness: the S1 run of T(adler32_z) at adler = 1, buf = 0, len = 16 from `wstore15` sticks, and not at `done`. -/
theorem adw : stuckB (runIR 1000 (.run (tl_adler 1 0 16) [] [], wstore15)) = true := by
  decide

/-- AD6: one cell short (len = L + 1), adler32_z has NO triple from the region, whatever the postcondition. -/
theorem adler_refuted (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 15 (fun _ => 0)) (eAdler 1 0 16) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 15 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc15] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (eAdler 1 0 16) (frag_adler 1 0 16) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [lift_adler, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 1000 (.run (tl_adler 1 0 16) [] [], wstore15)
  obtain ⟨hst, hnd⟩ := stuckB_spec adw
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

end Brownfield

#print axioms Brownfield.adler_refuted
