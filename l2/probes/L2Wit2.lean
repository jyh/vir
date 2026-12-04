/- Row 672 (O95, L2): refuter D's UNRUN K4 and K5 sub-parts, closed.
   - `y5_closed` at a τ = cap program (`let c:cap ← alloc(2) in ret c`), read at its decided run: it lands on Y5Post's
     CAPABILITY branch, the returned ⟨0⟩ owning exactly its region.
   - `preservation` at a top-level `free` step (M1's fourth, chained from its start) and at `letStep` steps (a let whose first
     term allocates and frees), separately. Every premise is proved; nothing is carried as a hypothesis. -/
import VIRL2

namespace VIRL2.W672
open VIRL1 VIRL2

theorem steps_of {n : Nat} {c : Config} {a : Atom₂} (h : (run₂ n c).1 = .ret a) : Steps₂ c (.ret a, (run₂ n c).2) :=
  Eq.mp (congrArg (Steps₂ c) (Prod.ext h rfl)) (run₂_steps n c)

/-! ## y5_closed at a capability-returning program. -/

/-- `let c:cap ← alloc(2) in ret c` -/
def CA : Tm₂ := .letOp .alloc [ci 2] tcap (.ret (vr 0))

theorem CA_typed : HasType₂ [] [] CA tcap := by
  unfold CA
  refine .alloc .int (.retCap rfl ⟨rfl, fun m hm => ?_⟩)
  rcases m with _ | m
  · exact absurd rfl hm
  · simp

set_option maxRecDepth 100000 in
theorem CA_run : (run₂ 5 (CA, Store.empty ⊎ Store.empty)).1 = .ret (.const (.cap 0)) := rfl

/-- **y5_closed at CA**, from the empty store and frame: it lands on Y5Post's CAPABILITY branch: the run returns ⟨0⟩ and the
    final fragment is exactly the region at 0. -/
theorem w_y5_closed_cap : ∃ σ' σq n, Steps₂ (CA, Store.empty ⊎ Store.empty) (.ret (.const (.cap 0)), σ') ∧
    σ' = σq ⊎ Store.empty ∧ IsRegion 0 n σq := by
  have hy := y5_closed CA_typed Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact wf_empty)
  have hs := steps_of CA_run
  obtain ⟨v, σq, hv, -, hσ, -, hQ⟩ := hy.2 _ _ hs
  have h0 : Atom.eval (.const (.cap 0) : Atom₂) = some (.const (.cap 0)) := rfl
  rw [h0] at hv
  cases hv
  rcases hQ with ⟨hc, -⟩ | ⟨-, p, n, hp, hreg⟩
  · exact absurd rfl hc
  · cases hp
    exact ⟨_, σq, n, hs, hσ, hreg⟩

/-! ## preservation at a top-level free step: M1's four decided steps, chained from its start. -/

def d1 : Config := (stepFn₂ M1 (Store.empty ⊎ Store.empty)).getD (M1, Store.empty)
def d2 : Config := (stepFn₂ d1.1 d1.2).getD d1
def d3 : Config := (stepFn₂ d2.1 d2.2).getD d2
def d4 : Config := (stepFn₂ d3.1 d3.2).getD d3

set_option maxRecDepth 100000 in
theorem t1 : stepFn₂ M1 (Store.empty ⊎ Store.empty) = some d1 := rfl
set_option maxRecDepth 100000 in
theorem t2 : stepFn₂ d1.1 d1.2 = some d2 := rfl
set_option maxRecDepth 100000 in
theorem t3 : stepFn₂ d2.1 d2.2 = some d3 := rfl
set_option maxRecDepth 100000 in
theorem t4 : stepFn₂ d3.1 d3.2 = some d4 := rfl

/-- M1's fourth step is its top-level `free` (decided: the term before it is a `letOp .free`). -/
theorem d3_free : ∃ as τ e, d3.1 = .letOp .free as τ e := ⟨_, _, _, rfl⟩

/-- **preservation at M1's free step**, its premises from three earlier applications along M1's decided run. -/
theorem w_preservation_free : ∃ Ω₄ σq₄, RT [] [] Ω₄ d4.1 tint ∧ OwnAll Ω₄ σq₄ ∧ Store.Disj σq₄ Store.empty ∧
    d4.2 = σq₄ ⊎ Store.empty ∧ Store.WF d4.2 := by
  obtain ⟨Ω₁, σq₁, ht₁, ho₁, hd₁, h1, hw₁⟩ :=
    preservation (RT.ofTyped M1_typed) (Ω := []) (σq := Store.empty) rfl (disj_empty_left Store.empty)
      (by rw [Store.union_empty]; exact wf_empty) (stepFn₂_sound t1)
  have s2 : Step₂ (d1.1, σq₁ ⊎ Store.empty) (d2.1, d2.2) := by rw [← h1]; exact stepFn₂_sound t2
  obtain ⟨Ω₂, σq₂, ht₂, ho₂, hd₂, h2, hw₂⟩ := preservation ht₁ ho₁ hd₁ (h1 ▸ hw₁) s2
  have s3 : Step₂ (d2.1, σq₂ ⊎ Store.empty) (d3.1, d3.2) := by rw [← h2]; exact stepFn₂_sound t3
  obtain ⟨Ω₃, σq₃, ht₃, ho₃, hd₃, h3, hw₃⟩ := preservation ht₂ ho₂ hd₂ (h2 ▸ hw₂) s3
  have s4 : Step₂ (d3.1, σq₃ ⊎ Store.empty) (d4.1, d4.2) := by rw [← h3]; exact stepFn₂_sound t4
  exact preservation ht₃ ho₃ hd₃ (h3 ▸ hw₃) s4

/-! ## preservation at letStep steps. -/

/-- `let y:int = (let c:cap ← alloc(1) in let u:unit ← free(c) in ret 3) in ret y` -/
def LS : Tm₂ := .letE tint (.letOp .alloc [ci 1] tcap (.letOp .free [vr 0] tunit (.ret (ci 3)))) (.ret (vr 0))

theorem LS_typed : HasType₂ [] [] LS tint := by
  unfold LS
  refine .letE .nil (.inr rfl) ?_ ?_
  · refine .alloc .int ?_
    refine .free rfl rfl ?_
    exact .ret (by simp [List.set]; mask_empty) .int
  · exact .ret (by mask_empty) (.var rfl rfl)

def l1 : Config := (stepFn₂ LS (Store.empty ⊎ Store.empty)).getD (LS, Store.empty)
def l2 : Config := (stepFn₂ l1.1 l1.2).getD l1

set_option maxRecDepth 100000 in
theorem u1 : stepFn₂ LS (Store.empty ⊎ Store.empty) = some l1 := rfl
set_option maxRecDepth 100000 in
theorem u2 : stepFn₂ l1.1 l1.2 = some l2 := rfl

/-- Both steps are under the let (decided: each source is a `letE` whose first term is not a `ret`). -/
theorem LS_let : (∃ e₁ e₂, LS = .letE tint e₁ e₂) ∧ ∃ e₁ e₂, l1.1 = .letE tint e₁ e₂ := ⟨⟨_, _, rfl⟩, _, _, rfl⟩

/-- **preservation at two letStep steps** of LS (the alloc, then the free, each under the let). -/
theorem w_preservation_letStep : ∃ Ω₂ σq₂, RT [] [] Ω₂ l2.1 tint ∧ OwnAll Ω₂ σq₂ ∧ Store.Disj σq₂ Store.empty ∧
    l2.2 = σq₂ ⊎ Store.empty ∧ Store.WF l2.2 := by
  obtain ⟨Ω₁, σq₁, ht₁, ho₁, hd₁, h1, hw₁⟩ :=
    preservation (RT.ofTyped LS_typed) (Ω := []) (σq := Store.empty) rfl (disj_empty_left Store.empty)
      (by rw [Store.union_empty]; exact wf_empty) (stepFn₂_sound u1)
  have s2 : Step₂ (l1.1, σq₁ ⊎ Store.empty) (l2.1, l2.2) := by rw [← h1]; exact stepFn₂_sound u2
  exact preservation ht₁ ho₁ hd₁ (h1 ▸ hw₁) s2

end VIRL2.W672

#print axioms VIRL2.W672.w_y5_closed_cap
#print axioms VIRL2.W672.w_preservation_free
#print axioms VIRL2.W672.d3_free
#print axioms VIRL2.W672.w_preservation_letStep
#print axioms VIRL2.W672.LS_let
