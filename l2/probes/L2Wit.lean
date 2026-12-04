/- Row 671 (O95, L2): CLOSED witnesses for `y5_closed` and `preservation`, the two L2 headlines that nothing in the tree applies
   (the 2026-12-03 L1–L5 statement refuter pass, refuter C's K14). Every premise is proved; nothing is carried as a hypothesis.
   y5_closed is read at M1's decided run and lands on Y5Post's non-capability branch; preservation is applied twice, at M1's
   first two decided steps, the second application's premises discharged by the first's conclusion. -/
import VIRL2

namespace VIRL2.W671
open VIRL1 VIRL2

/-- A decided run as a ⟶₂ run. -/
theorem steps_of {n : Nat} {c : Config} {a : Atom₂} (h : (run₂ n c).1 = .ret a) : Steps₂ c (.ret a, (run₂ n c).2) :=
  Eq.mp (congrArg (Steps₂ c) (Prod.ext h rfl)) (run₂_steps n c)

theorem M1_run0 : (run₂ 20 (M1, Store.empty ⊎ Store.empty)).1 = .ret (ci 7) := by
  rw [Store.union_empty]; exact M1_run

/-- **y5_closed at M1** (alloc, store, load, free) from the empty store and the empty frame: its premise is M1's closed typing,
    the triple's three are proved, and at M1's decided run it lands on its MAIN side: the ret of 7, a typed int, the empty store. -/
theorem w_y5_closed : ∃ σ' v σq, Steps₂ (M1, Store.empty ⊎ Store.empty) (.ret (ci 7), σ') ∧ (ci 7 : Atom₂).eval = some v ∧
    σ' = σq ⊎ Store.empty ∧ HasTypeA₂ [] v tint ∧ σq = Store.empty := by
  have hy := y5_closed M1_typed Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact wf_empty)
  have hs := steps_of M1_run0
  obtain ⟨v, σq, hv, -, hσ, -, hQ⟩ := hy.2 _ _ hs
  rcases hQ with ⟨-, ht, he⟩ | ⟨hc, -⟩
  · exact ⟨_, v, σq, hs, hv, hσ, ht, he⟩
  · exact absurd hc (by decide)

/-- M1's first two steps, decided by `stepFn₂` from the empty store. -/
def c1 : Config := (stepFn₂ M1 (Store.empty ⊎ Store.empty)).getD (M1, Store.empty)
def c2 : Config := (stepFn₂ c1.1 c1.2).getD c1

set_option maxRecDepth 100000 in
theorem M1_step1 : stepFn₂ M1 (Store.empty ⊎ Store.empty) = some c1 := rfl

set_option maxRecDepth 100000 in
theorem M1_step2 : stepFn₂ c1.1 c1.2 = some c2 := rfl

/-- **preservation at M1's first two decided steps.** The first application's premises: M1's typing (Ω = []), the empty owned
    store, the empty frame, WF, and the decided alloc step. The second's: exactly what the first concludes, and the decided store
    step from the configuration the first reached. -/
theorem w_preservation : ∃ Ω₂ σq₂, RT [] [] Ω₂ c2.1 tint ∧ OwnAll Ω₂ σq₂ ∧ Store.Disj σq₂ Store.empty ∧
    c2.2 = σq₂ ⊎ Store.empty ∧ Store.WF c2.2 := by
  obtain ⟨Ω₁, σq₁, ht₁, ho₁, hd₁, h1, hw₁⟩ :=
    preservation (RT.ofTyped M1_typed) (Ω := []) (σq := Store.empty) rfl (disj_empty_left Store.empty)
      (by rw [Store.union_empty]; exact wf_empty) (stepFn₂_sound M1_step1)
  have hs2 : Step₂ (c1.1, σq₁ ⊎ Store.empty) (c2.1, c2.2) := by
    rw [← h1]; exact stepFn₂_sound M1_step2
  exact preservation ht₁ ho₁ hd₁ (h1 ▸ hw₁) hs2

end VIRL2.W671

#print axioms VIRL2.W671.w_y5_closed
#print axioms VIRL2.W671.w_preservation
