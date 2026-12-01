/-
  STATUS-vir row 513, G4 (PREDICTIONS-TL-GREEN): the dual of greenL over T's LAYER term for plant_R1 (`i <= n`). Take greenL's own
  contract at p = 0, n = 16, L = 16, with src cells 0. Then -2^31 ≤ n < 2^31, min n 16 ≤ L, and every cell is in 0..255. Under that
  contract the layer plant has NO triple, for any postcondition: `r1_refutedL`, in the shape of the spike's `r1_refuted`
  (Refute.lean). `greenL_false_R1` states this against greenL's statement itself.
  The witness `r1w0L` is checked by kernel evaluation (`decide`): the S1 run of T's layer term sticks, and it sticks at the load of
  src[16]. The control is `greenW0L`: the green layer term on the same input finishes with bits 32 0.
  The step bound 700 was stated before these runs, in attempts/TLRefuteMut.lean's header (T's interpreter: plant_R1 stuck at step
  585, sum_copy done at step 586). The red came first: the same shape over tl_sum_copy is refuted at the witness's `decide` (bf-045).
-/
import Brownfield.Refute
import Brownfield.TLGreen

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- A run that finished with a `bits 32` whose signed value is k. -/
def doneB32L (s : St × Store) (k : Int) : Bool :=
  match s.1 with
  | .done (.const (.bits .w32 x)) => decide (x.toInt = k)
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- G4's witness, on `wstore` (cells 0): the S1 run of T's layer term for plant_R1 sticks, at the load of src[16]. -/
theorem r1w0L :
    stuckB (runIR 700 (.run (tl_plant_R1 0 16) [] [], wstore)) = true ∧
    stuckAtLoad16 (runIR 700 (.run (tl_plant_R1 0 16) [] [], wstore)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The control: the green layer term, same input, finishes with bits 32 0. -/
theorem greenW0L : doneB32L (runIR 700 (.run (tl_sum_copy 0 16) [] [], wstore)) 0 = true := by
  decide

/-- G4: under greenL's contract (a 16-cell src of 0s, n = 16), T's layer term for plant_R1 has NO triple, whatever the
  postcondition. -/
theorem r1_refutedL (Q : Atom₂ → Assn) : ¬ Triple (RegionAt 0 16 (fun _ => 0)) (raiseT (tl_plant_R1 0 16)) Q := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 16 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc_empty] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hns := s1_nostick (raiseT (tl_plant_R1 0 16)) (tl_frag_plant_R1 0 16) (σq ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [tl_lift_plant_R1, ← hσ] at hns
  obtain ⟨m, hm⟩ := runIR_irn 700 (.run (tl_plant_R1 0 16) [] [], wstore)
  obtain ⟨hst, hnd⟩ := stuckB_spec r1w0L.1
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst
  exact hnd w σ' heq

/-- G4 against greenL's statement itself: the statement greenL proves for tl_sum_copy is FALSE for tl_plant_R1. -/
theorem greenL_false_R1 : ¬ ∀ (p n : Int) (L : Nat) (f : Int → Int), -2147483648 ≤ n → n < 2147483648 → min n 16 ≤ L →
    (∀ j, 0 ≤ f j ∧ f j ≤ 255) → Triple (RegionAt p L f) (raiseT (tl_plant_R1 p n)) (PostL p L f (min n 16)) :=
  fun h => r1_refutedL _ (h 0 16 16 (fun _ => 0) (by decide) (by decide) (by decide) (fun _ => by simp))

end Brownfield

#print axioms Brownfield.r1w0L
#print axioms Brownfield.greenW0L
#print axioms Brownfield.r1_refutedL
#print axioms Brownfield.greenL_false_R1
