/-
  BROWNFIELD, STATUS-vir row 473, the dual (the brief's refuter, R3 H2): plant_R1's triple is FALSE under green's own contract (src a
  16-cell region of 0s, n = 16; green's hypotheses hold with L = 16). The proof: `alloc_axiom` on the empty store gives a store
  fragment σq with `RegionAt 0 16 (fun _ => 0)`, disjoint from the empty frame and well formed. `opStep` computes the whole store to
  `wstore`. A triple for eR1 would give, through `s1_nostick`, that the S1 run of `t_plantR1 0 16` from `wstore` never sticks outside
  `done`. `r1w0`, by kernel evaluation, shows that it does stick (at the load of src[16]).
-/
import Brownfield.NoStick
import Brownfield.Witness

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- The store `alloc 16` makes from the empty store. -/
def wstore : Store :=
  ⟨Store.fill (Store.empty ⊎ Store.empty).H 0 0 16, (Store.empty ⊎ Store.empty).R.insert 0 16⟩

theorem opStep_alloc_empty :
    opStep .alloc [.const (.int 16)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), wstore) := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- BF6's witness again, on `wstore` (cells 0): the S1 run of T(plant_R1) sticks, and not at `done`. -/
theorem r1w0 : stuckB (runIR 500 (.run (t_plantR1 0 16) [] [], wstore)) = true := by
  decide

theorem runIR_irn : ∀ (k : Nat) (s : St × Store), ∃ m, IRN m s (runIR k s)
  | 0, s => ⟨0, .refl _⟩
  | k + 1, s => by
    unfold runIR
    cases h : stepIR s with
    | none => exact ⟨0, .refl _⟩
    | some s' =>
      obtain ⟨m, hm⟩ := runIR_irn k s'
      exact ⟨m + 1, .step h hm⟩

theorem stuckB_spec {t : St × Store} (h : stuckB t = true) : stepIR t = none ∧ ∀ v σ', t ≠ (.done v, σ') := by
  obtain ⟨st, σ⟩ := t
  cases st with
  | done v => simp [stuckB] at h
  | run c ρ k =>
    refine ⟨?_, fun v σ' heq => by cases heq⟩
    simpa [stuckB, Option.isNone_iff_eq_none] using h

/-- Row 473's dual: under green's contract (a 16-cell src of 0s, n = 16), plant_R1 has NO triple, whatever the postcondition. -/
theorem r1_refuted (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 16 (fun _ => 0)) (eR1 0 16) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 16 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc_empty] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (eR1 0 16) (frag_R1 0 16) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [lift_R1, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 500 (.run (t_plantR1 0 16) [] [], wstore)
  obtain ⟨hst, hnd⟩ := stuckB_spec r1w0
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

end Brownfield

#print axioms Brownfield.r1_refuted
