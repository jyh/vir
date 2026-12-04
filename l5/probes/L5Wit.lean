/- Row 671 (O95, L5): the refuter pass's LOW on `pres₅` / `progress₅` (refuter C, K12): no closed L1′ program had a ⊢₅ typing
   in the tree, so the chain pres₅ / progress₅ → steps₅_rt → rt_triple₅ → y5_closed₅ ended at no program. Here a CLOSED program
   that makes a LENDING call is typed ⊢₅ by the rules' constructors, and:
   - y5_closed₅ is read at its decided run, which reaches the ret of 5 with Y5Post₅'s non-capability branch;
   - pres₅ is applied at its first three decided steps (the alloc, the lending call, the hand-back), each application's
     premises discharged by the previous one's conclusion;
   - progress₅ is applied at the two configurations inside the call (Ω from pres₅), and lands on the STEP side there.
   Every premise is proved; nothing is carried as a hypothesis. -/
import VIRL5

namespace VIRL5.W671
open VIRL1 VIRL2 VIRL5

/-- G: `λ(y:int)[c]. ret y [c]`: takes an int and ONE lent capability, and hands both back. -/
def G : Atom₅ := .lam t5int 1 (.retK (.var 1) [.var 0])

/-- P: `let c:cap ← alloc(1) in let x:int, c′ ⇐ G 5 [c] in let u:unit ← free(c′) in ret x`. -/
def P : Tm₅ :=
  .letOp .alloc [.const (.int 1)] t5cap <|
  .letK t5int 1 (.appK G (.const (.int 5)) [.var 0]) <|
  .letOp .free [.var 0] t5unit <|
  .ret (.var 2)

theorem G_typed : HasTypeA₅ [t5cap] G (.arr t5int 1 t5int) := by
  refine .lam (Δ₀ := [false, false]) rfl rfl (fun n => by rcases n with _ | _ | n <;> simp) rfl ?_
  exact .retK (ns := [0]) rfl (.var rfl rfl)
    ⟨by simp, by simp [t5cap], fun n => by rcases n with _ | _ | _ | n <;> simp⟩

/-- **P is ⊢₅-typed, closed:** `HasType₅ [] [] P t5int 0`, its lending call typed by `letK` over `appK` at k = 1. -/
theorem P_typed : HasType₅ [] [] P t5int 0 := by
  refine .alloc .int ?_
  refine .letK (Δ₁ := [true]) (Δ₂ := [false]) (.left .nil) rfl ?_ ?_
  · exact .appK (ns := [0]) G_typed .int ⟨by simp, by simp [t5cap], fun n => by rcases n with _ | n <;> simp⟩
  · refine .free rfl rfl ?_
    exact .ret (fun n => by rcases n with _ | _ | _ | _ | n <;> simp) (.var rfl rfl)

/-! ## y5_closed₅ read at P's decided run. -/

theorem steps_of {n : Nat} {c : Config₅} {a : Atom₅} (h : (run₅ n c).1 = .ret a) : Steps₅ c (.ret a, (run₅ n c).2) :=
  Eq.mp (congrArg (Steps₅ c) (Prod.ext h rfl)) (run₅_steps n c)

set_option maxRecDepth 100000 in
theorem P_run : (run₅ 10 (P, Store.empty ⊎ Store.empty)).1 = .ret (.const (.int 5)) := rfl

/-- **y5_closed₅ at P**, from the empty store and frame: its premise is P's closed typing, the triple's three are proved, and at
    P's decided run it lands on its MAIN side: the ret of 5, a typed int, no capability handed out, the empty store. -/
theorem w_y5_closed₅ : ∃ σ' v σq, Steps₅ (P, Store.empty ⊎ Store.empty) (.ret (.const (.int 5)), σ') ∧
    Atom₅.eval (.const (.int 5)) = some v ∧ σ' = σq ⊎ Store.empty ∧ HasTypeA₅ [] v t5int ∧ σq = Store.empty := by
  have hy := y5_closed₅ P_typed Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact VIRL2.wf_empty)
  have hs := steps_of P_run
  obtain ⟨v, σq, hv, -, hσ, -, hQ⟩ := hy.2.1 _ _ hs
  rcases hQ with ⟨-, ht, ps, -, hlen, hown⟩ | ⟨hc, -⟩
  · rw [List.length_eq_zero_iff] at hlen
    subst hlen
    exact ⟨_, v, σq, hs, hv, hσ, ht, hown⟩
  · exact absurd hc (by decide)

/-! ## pres₅ through the lending call, and progress₅ inside it. -/

/-- The configurations P's run reaches, written out: after the alloc (c at base 0), after the call (G's body, the lent
    capability and the argument substituted), after the hand-back (x and c′ substituted). -/
def E1 : Tm₅ := .letK t5int 1 (.appK G (.const (.int 5)) [.const (.cap 0)]) (.letOp .free [.var 0] t5unit (.ret (.var 2)))
def E2 : Tm₅ := .letK t5int 1 (.retK (.const (.int 5)) [.const (.cap 0)]) (.letOp .free [.var 0] t5unit (.ret (.var 2)))
def E3 : Tm₅ := .letOp .free [.const (.cap 0)] t5unit (.ret (.const (.int 5)))

def σ1 : Store := ((stepFn₅ P (Store.empty ⊎ Store.empty)).map Prod.snd).getD Store.empty

set_option maxRecDepth 100000 in
theorem s1 : stepFn₅ P (Store.empty ⊎ Store.empty) = some (E1, σ1) := rfl
set_option maxRecDepth 100000 in
theorem s2 : stepFn₅ E1 σ1 = some (E2, σ1) := rfl
set_option maxRecDepth 100000 in
theorem s3 : stepFn₅ E2 σ1 = some (E3, σ1) := rfl

/-- **pres₅, three times along P's run:** at the alloc (from P's typing at Ω = [], the empty owned store and frame), at the
    lending call and at the hand-back (each from the previous application's conclusion and the next decided step). -/
theorem w_pres₅ : ∃ Ω₃ σq₃, RT₅ [] [] Ω₃ E3 t5int 0 ∧ OwnAll Ω₃ σq₃ ∧ Store.Disj σq₃ Store.empty ∧
    σ1 = σq₃ ⊎ Store.empty ∧ Store.WF σ1 := by
  obtain ⟨Ω₁, σq₁, ht₁, ho₁, hd₁, h1, hw₁⟩ := pres₅ (stepFn₅_sound s1) (RT₅.ofTyped P_typed) (Ω := []) (σq := Store.empty)
    (σf := Store.empty) rfl (disj_empty_left _) (by rw [Store.union_empty]; exact VIRL2.wf_empty) rfl
  obtain ⟨Ω₂, σq₂, ht₂, ho₂, hd₂, h2, hw₂⟩ := pres₅ (stepFn₅_sound s2) ht₁ ho₁ hd₁ (by rw [← h1]; exact hw₁) h1
  exact pres₅ (stepFn₅_sound s3) ht₂ ho₂ hd₂ (by rw [← h2]; exact hw₂) h2

theorem E1_not_terminal : ¬ E1.IsTerminal := fun h => h
theorem E2_not_terminal : ¬ E2.IsTerminal := fun h => h

theorem E1_no_fault (σ : Store) : ¬ IndexFault₅ (E1, σ) := by
  intro h; unfold E1 at h; cases h with | letK h' => cases h'

theorem E2_no_fault (σ : Store) : ¬ IndexFault₅ (E2, σ) := by
  intro h; unfold E2 at h; cases h with | letK h' => cases h'

/-- **progress₅ at the two configurations inside the lending call**, its premises from pres₅'s conclusions (Ω's regions live
    by `OwnAll.live`): at each it lands on the STEP side, the terminal and index-fault sides refuted. -/
theorem w_progress₅ : (∃ c, Step₅ (E1, σ1) c) ∧ (∃ c, Step₅ (E2, σ1) c) := by
  obtain ⟨Ω₁, σq₁, ht₁, ho₁, hd₁, h1, hw₁⟩ := pres₅ (stepFn₅_sound s1) (RT₅.ofTyped P_typed) (Ω := []) (σq := Store.empty)
    (σf := Store.empty) rfl (disj_empty_left _) (by rw [Store.union_empty]; exact VIRL2.wf_empty) rfl
  obtain ⟨Ω₂, σq₂, ht₂, ho₂, hd₂, h2, hw₂⟩ := pres₅ (stepFn₅_sound s2) ht₁ ho₁ hd₁ (by rw [← h1]; exact hw₁) h1
  have e1 : σ1 = σq₁ ⊎ Store.empty := h1
  have e2 : σ1 = σq₂ ⊎ Store.empty := h2
  have p1 := progress₅ (σ := σ1) ht₁ hw₁ (fun p hp => by rw [e1]; exact ho₁.live hp Store.empty)
  have p2 := progress₅ (σ := σ1) ht₂ hw₂ (fun p hp => by rw [e2]; exact ho₂.live hp Store.empty)
  refine ⟨?_, ?_⟩
  · rcases p1 with h | h | h
    · exact absurd h E1_not_terminal
    · exact h
    · exact absurd h (E1_no_fault _)
  · rcases p2 with h | h | h
    · exact absurd h E2_not_terminal
    · exact h
    · exact absurd h (E2_no_fault _)

end VIRL5.W671

#print axioms VIRL5.W671.P_typed
#print axioms VIRL5.W671.w_y5_closed₅
#print axioms VIRL5.W671.w_pres₅
#print axioms VIRL5.W671.w_progress₅
