/- Row 684 (O95, L2): CLOSED witnesses for the three M5 roots that `chain_close.py` found applied nowhere (`M5_typed`,
   `M5_meaning`, `M5_triple`; harness/HEADLINE-APPS-2026-12-03.md ADDENDUM 2). The conservative-extension chains end at them.
   - M5_meaning at two stores: the empty one and a store holding one cell (it is stated for EVERY σ).
   - M5's run from the empty store, read off M5_meaning by `adequacy₂` (no kernel run).
   - M5_triple at P = emp, its precondition inhabited by the empty store, read at that run: the value is 55, the owned part empty.
   - M5_typed as y5_closed's premise, read at that run: the non-capability branch, a typed int, the empty store.
   Every premise is proved; nothing is carried as a hypothesis. -/
import VIRL2

namespace VIRL2.W684
open VIRL1 VIRL2

/-- A store holding one cell (3 ↦ 7) and no region. -/
def σc : Store := ⟨Finmap.singleton 3 7, ∅⟩

/-- **M5_meaning at two stores:** the empty one and σc, each left as it was. -/
theorem w_M5_meaning : den₂ (M5, Store.empty) = Part.some (ci 55, Store.empty) ∧ den₂ (M5, σc) = Part.some (ci 55, σc) :=
  ⟨M5_meaning _, M5_meaning _⟩

/-- M5's run from the empty store and frame, from its meaning by adequacy₂. -/
theorem M5_steps : ∃ a, Steps₂ (M5, Store.empty ⊎ Store.empty) (.ret a, Store.empty ⊎ Store.empty) ∧ a.eval = some (ci 55) :=
  adequacy₂ (by rw [M5_meaning]; exact Part.mem_some _)

/-- **M5_triple at P = emp:** the precondition holds of the empty store, and the triple read at M5's run gives the value 55
    and an empty owned part. -/
theorem w_M5_triple : Assn.emp Store.empty ∧ ∃ a v σq, Steps₂ (M5, Store.empty ⊎ Store.empty) (.ret a, Store.empty ⊎ Store.empty) ∧
    a.eval = some v ∧ v = ci 55 ∧ Assn.emp σq := by
  obtain ⟨a, hs, -⟩ := M5_steps
  have ht := M5_triple Assn.emp Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact wf_empty)
  obtain ⟨v, σq, hv, -, -, -, hv55, he⟩ := ht.2 a _ hs
  exact ⟨rfl, a, v, σq, hs, hv, hv55, he⟩

/-- **M5_typed, applied:** y5_closed's premise at M5, read at M5's run from the empty store and frame. It lands on Y5Post's
    non-capability branch: a typed int and the empty store. -/
theorem w_M5_typed : ∃ a v σq, Steps₂ (M5, Store.empty ⊎ Store.empty) (.ret a, Store.empty ⊎ Store.empty) ∧ a.eval = some v ∧
    HasTypeA₂ [] v tint ∧ σq = Store.empty := by
  obtain ⟨a, hs, -⟩ := M5_steps
  have hy := y5_closed M5_typed Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact wf_empty)
  obtain ⟨v, σq, hv, -, -, -, hQ⟩ := hy.2 _ _ hs
  rcases hQ with ⟨-, ht, he⟩ | ⟨hc, -⟩
  · exact ⟨a, v, σq, hs, hv, ht, he⟩
  · exact absurd hc (by decide)

end VIRL2.W684

#print axioms VIRL2.W684.w_M5_meaning
#print axioms VIRL2.W684.w_M5_triple
#print axioms VIRL2.W684.w_M5_typed
