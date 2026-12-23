/-
  STATUS-vir row 514 (PREDICTIONS-R2-DUAL): plant_R2's DUAL, in both modes. plant_R2 clamps n to 17, so with n ≥ 17 it writes
  buf[16], one past the 16-cell buf. Take the green contract at p = 0, n = 17, L = 17, with src cells 0. Then min n 16 = 16 ≤ L,
  every cell is in 0..255, and n is an i32. Under that contract plant_R2 has NO triple, for any postcondition:
  - `r2_refuted` over the int term (`eR2`), in the int mode;
  - `r2_refutedL` over T's layer term, in the layer mode.
  The statement forms are `green_false_R2` and `greenL_false_R2`.
  Each witness is checked by kernel evaluation (`decide`). The S1 run sticks at the STORE buf[16], the symptom line (BF9), never at
  a load. The step bound 700 was stated before these runs, in attempts/R2RefuteMut.lean's header (T's interpreter: int 469, layer
  590). The red came first: the same shape over the green term fails at each witness's `decide` (bf-047).
-/
import Brownfield.TLRefute

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- The store `alloc 17` makes from the empty store. -/
def wstore17 : Store :=
  ⟨Store.fill (Store.empty ⊎ Store.empty).H 0 0 17, (Store.empty ⊎ Store.empty).R.insert 0 17⟩

theorem opStep_alloc_empty17 :
    opStep .alloc [.const (.int 17)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), wstore17) := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The int mode's witness, on `wstore17` (cells 0): the S1 run of T(plant_R2) sticks, at the store buf[16]. -/
theorem r2w0 :
    stuckB (runIR 700 (.run (t_plantR2 0 17) [] [], wstore17)) = true ∧
    stuckAtStore17_16 (runIR 700 (.run (t_plantR2 0 17) [] [], wstore17)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The layer mode's witness, on `wstore17`: the S1 run of T's layer term for plant_R2 sticks, at the store buf[16]. -/
theorem r2w0L :
    stuckB (runIR 700 (.run (tl_plant_R2 0 17) [] [], wstore17)) = true ∧
    stuckAtStore17_16 (runIR 700 (.run (tl_plant_R2 0 17) [] [], wstore17)) = true := by
  decide

/-- Row 514, the int mode: under green's contract (a 17-cell src of 0s, n = 17), plant_R2 has NO triple, whatever the
  postcondition. -/
theorem r2_refuted (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 17 (fun _ => 0)) (eR2 0 17) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 17 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc_empty17] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (eR2 0 17) (frag_R2 0 17) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [lift_R2, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 700 (.run (t_plantR2 0 17) [] [], wstore17)
  obtain ⟨hst, hnd⟩ := stuckB_spec r2w0.1
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

/-- Row 514, the layer mode: under greenL's contract (a 17-cell src of 0s, n = 17), T's layer term for plant_R2 has NO triple,
  whatever the postcondition. -/
theorem r2_refutedL (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 17 (fun _ => 0)) (raiseT (tl_plant_R2 0 17)) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 17 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc_empty17] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (raiseT (tl_plant_R2 0 17)) (tl_frag_plant_R2 0 17) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [tl_lift_plant_R2, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 700 (.run (tl_plant_R2 0 17) [] [], wstore17)
  obtain ⟨hst, hnd⟩ := stuckB_spec r2w0L.1
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

/-- R2d, the int mode: the statement `green` proves for sum_copy is FALSE for plant_R2. -/
theorem green_false_R2 : ¬ ∀ (p n : Int) (L : Nat) (f : Int → Int), min n 16 ≤ L → (∀ j, 0 ≤ f j ∧ f j ≤ 255) →
    Triple (RegionAt p L f) (eR2 p n) (Post p L f (min n 16)) :=
  fun h => r2_refuted _ (h 0 17 17 (fun _ => 0) (by decide) (fun _ => by simp))

/-- R2d, the layer mode: the statement `greenL` proves for tl_sum_copy is FALSE for tl_plant_R2. -/
theorem greenL_false_R2 : ¬ ∀ (p n : Int) (L : Nat) (f : Int → Int), -2147483648 ≤ n → n < 2147483648 → min n 16 ≤ L →
    (∀ j, 0 ≤ f j ∧ f j ≤ 255) → Triple (RegionAt p L f) (raiseT (tl_plant_R2 p n)) (PostL p L f (min n 16)) :=
  fun h => r2_refutedL _ (h 0 17 17 (fun _ => 0) (by decide) (by decide) (by decide) (fun _ => by simp))

end Brownfield

#print axioms Brownfield.r2w0
#print axioms Brownfield.r2w0L
#print axioms Brownfield.r2_refuted
#print axioms Brownfield.r2_refutedL
#print axioms Brownfield.green_false_R2
#print axioms Brownfield.greenL_false_R2
