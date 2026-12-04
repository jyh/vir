/- Row 672 (O95, L5): refuter D's UNRUN K13 sub-part, closed: pres₅ / progress₅ at a lending call of k = 2. P2 allocates two
   capabilities, lends BOTH to G2 (`λ(y:int)[c₁ c₂]. ret y [c₁ c₂]`), frees both handed back, and returns y. P2 is ⊢₅-typed by
   the rules' constructors; y5_closed₅ is read at its decided run; pres₅ is chained along its first four decided steps (two
   allocs, the call, the hand-back); progress₅ lands on the STEP side at the call. Nothing is carried as a hypothesis. -/
import VIRL5

namespace VIRL5.W672
open VIRL1 VIRL2 VIRL5

/-- G2: borrows TWO capabilities and hands both back. -/
def G2 : Atom₅ := .lam t5int 2 (.retK (.var 2) [.var 0, .var 1])

/-- The continuation after the call: free both handed-back capabilities, return the int. -/
def Kc2 : Tm₅ := .letOp .free [.var 0] t5unit (.letOp .free [.var 2] t5unit (.ret (.var 4)))

/-- P2: `let c₁ ← alloc(1) in let c₂ ← alloc(1) in let x, c₁′, c₂′ ⇐ G2 5 [c₂ c₁] in free · free · ret x`. -/
def P2 : Tm₅ :=
  .letOp .alloc [.const (.int 1)] t5cap <|
  .letOp .alloc [.const (.int 1)] t5cap <|
  .letK t5int 2 (.appK G2 (.const (.int 5)) [.var 0, .var 1]) Kc2

theorem G2_typed : HasTypeA₅ [t5cap, t5cap] G2 (.arr t5int 2 t5int) := by
  refine .lam (Δ₀ := [false, false, false]) rfl rfl (fun n => by rcases n with _ | _ | _ | n <;> simp) rfl ?_
  exact .retK (ns := [0, 1]) rfl (.var rfl rfl)
    ⟨by simp, by simp [t5cap], fun n => by rcases n with _ | _ | _ | _ | _ | _ | n <;> simp⟩

theorem Kc2_typed : HasType₅ [t5cap, t5cap, t5int, t5cap, t5cap] [true, true, false, false, false] Kc2 t5int 0 := by
  refine .free rfl rfl ?_
  refine .free (n := 2) rfl rfl ?_
  exact .ret (fun n => by rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp) (.var rfl rfl)

/-- **P2 is ⊢₅-typed, closed**, its lending call of TWO capabilities typed by `letK` over `appK` at k = 2. -/
theorem P2_typed : HasType₅ [] [] P2 t5int 0 := by
  refine .alloc .int ?_
  refine .alloc .int ?_
  refine .letK (Δ₁ := [true, true]) (Δ₂ := [false, false]) (.left (.left .nil)) rfl ?_ Kc2_typed
  exact .appK (ns := [0, 1]) G2_typed .int
    ⟨by simp, by simp [t5cap], fun n => by rcases n with _ | _ | n <;> simp⟩

theorem steps_of {n : Nat} {c : Config₅} {a : Atom₅} (h : (run₅ n c).1 = .ret a) : Steps₅ c (.ret a, (run₅ n c).2) :=
  Eq.mp (congrArg (Steps₅ c) (Prod.ext h rfl)) (run₅_steps n c)

set_option maxRecDepth 100000 in
theorem P2_run : (run₅ 12 (P2, Store.empty ⊎ Store.empty)).1 = .ret (.const (.int 5)) := rfl

/-- **y5_closed₅ at P2**: the ret of 5, a typed int, no capability handed out, the empty store (both regions freed). -/
theorem w_y5_closed₅_k2 : ∃ σ' v σq, Steps₅ (P2, Store.empty ⊎ Store.empty) (.ret (.const (.int 5)), σ') ∧
    Atom₅.eval (.const (.int 5)) = some v ∧ σ' = σq ⊎ Store.empty ∧ HasTypeA₅ [] v t5int ∧ σq = Store.empty := by
  have hy := y5_closed₅ P2_typed Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact VIRL2.wf_empty)
  have hs := steps_of P2_run
  obtain ⟨v, σq, hv, -, hσ, -, hQ⟩ := hy.2.1 _ _ hs
  rcases hQ with ⟨-, ht, ps, -, hlen, hown⟩ | ⟨hc, -⟩
  · rw [List.length_eq_zero_iff] at hlen
    subst hlen
    exact ⟨_, v, σq, hs, hv, hσ, ht, hown⟩
  · exact absurd hc (by decide)

/-- The call configuration, written out: both capabilities allocated (bases 0 and 1) and lent. -/
def EC : Tm₅ := .letK t5int 2 (.appK G2 (.const (.int 5)) [.const (.cap 1), .const (.cap 0)]) Kc2

def f1 : Config₅ := (stepFn₅ P2 (Store.empty ⊎ Store.empty)).getD (P2, Store.empty)
def σ2 : Store := ((stepFn₅ f1.1 f1.2).map Prod.snd).getD Store.empty
def f3 : Config₅ := (stepFn₅ EC σ2).getD (EC, σ2)
def f4 : Config₅ := (stepFn₅ f3.1 f3.2).getD f3

set_option maxRecDepth 100000 in
theorem v1 : stepFn₅ P2 (Store.empty ⊎ Store.empty) = some f1 := rfl
set_option maxRecDepth 100000 in
theorem v2 : stepFn₅ f1.1 f1.2 = some (EC, σ2) := rfl
set_option maxRecDepth 100000 in
theorem v3 : stepFn₅ EC σ2 = some f3 := rfl
set_option maxRecDepth 100000 in
theorem v4 : stepFn₅ f3.1 f3.2 = some f4 := rfl

theorem EC_not_terminal : ¬ EC.IsTerminal := fun h => h

theorem EC_no_fault (σ : Store) : ¬ IndexFault₅ (EC, σ) := by
  intro h; unfold EC at h; cases h with | letK h' => cases h'

/-- **pres₅ along P2's first four decided steps** (two allocs, the k = 2 call, the hand-back), each from the previous
    application's conclusion; and **progress₅ at the call**, on its STEP side. -/
theorem w_pres₅_progress₅_k2 : (∃ Ω₄ σq₄, RT₅ [] [] Ω₄ f4.1 t5int 0 ∧ OwnAll Ω₄ σq₄ ∧ Store.Disj σq₄ Store.empty ∧
    f4.2 = σq₄ ⊎ Store.empty ∧ Store.WF f4.2) ∧ ∃ c, Step₅ (EC, σ2) c := by
  obtain ⟨Ω₁, σq₁, ht₁, ho₁, hd₁, h1, hw₁⟩ := pres₅ (stepFn₅_sound v1) (RT₅.ofTyped P2_typed) (Ω := [])
    (σq := Store.empty) (σf := Store.empty) rfl (disj_empty_left _) (by rw [Store.union_empty]; exact VIRL2.wf_empty) rfl
  obtain ⟨Ω₂, σq₂, ht₂, ho₂, hd₂, h2, hw₂⟩ := pres₅ (stepFn₅_sound v2) ht₁ ho₁ hd₁ (by rw [← h1]; exact hw₁) h1
  obtain ⟨Ω₃, σq₃, ht₃, ho₃, hd₃, h3, hw₃⟩ := pres₅ (stepFn₅_sound v3) ht₂ ho₂ hd₂ (by rw [← h2]; exact hw₂) h2
  have hp4 := pres₅ (stepFn₅_sound v4) ht₃ ho₃ hd₃ (by rw [← h3]; exact hw₃) h3
  have e2 : σ2 = σq₂ ⊎ Store.empty := h2
  have p := progress₅ (σ := σ2) ht₂ hw₂ (fun p hp => by rw [e2]; exact ho₂.live hp Store.empty)
  refine ⟨hp4, ?_⟩
  rcases p with h | h | h
  · exact absurd h EC_not_terminal
  · exact h
  · exact absurd h (EC_no_fault _)

end VIRL5.W672

#print axioms VIRL5.W672.P2_typed
#print axioms VIRL5.W672.w_y5_closed₅_k2
#print axioms VIRL5.W672.w_pres₅_progress₅_k2
