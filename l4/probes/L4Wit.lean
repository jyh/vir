/- Row 671 (O95, L4): CLOSED witnesses for `frame₄`, `triple₄_adequate`, `ce_fwd` and `ce_bwd`, the four L4 headlines that
   nothing in the tree applies (the 2026-12-03 L1–L5 statement refuter pass, refuter C's K14). Every premise is proved; nothing
   is carried as a hypothesis.
   - triple₄_adequate: N1_S read at a decided run of N1 (alloc, store, newlock, the two INCs under par, the join, acquire, load,
     release) that REACHES N1's ret.
   - frame₄: R is lock-blind and owns a live region (three cells at base 0); the framed precondition is inhabited, and the framed
     triple, read through triple₄_adequate at N1's decided run beside R, reaches the ret with R still owned.
   - CE: both directions at M1's decided first step, at a NON-empty lock table; ce_bwd's step premise is ce_fwd's conclusion. -/
import VIRL4

namespace VIRL4.W671
open VIRL1 VIRL2 VIRL4

/-! ## CE, both directions, at M1's decided first step and a non-empty lock table. -/

/-- M1's first step from the empty store, decided by `stepFn₂`. -/
def m1 : Config := (stepFn₂ M1 Store.empty).getD (M1, Store.empty)

set_option maxRecDepth 100000 in
theorem m1_step : stepFn₂ M1 Store.empty = some m1 := rfl

def L0 : List LockSt := [LockSt.held 5, LockSt.free 9]

/-- **ce_fwd, closed:** M1's decided alloc step, embedded, at the table [held 5, free 9]. -/
theorem w_ce_fwd : Step₄ (ιT M1, ⟨Store.empty, L0⟩) (ιT m1.1, ⟨m1.2, L0⟩) :=
  ce_fwd (c := (M1, Store.empty)) (stepFn₂_sound m1_step) L0

/-- **ce_bwd, closed:** its step premise is ce_fwd's conclusion; it returns an L2 step of M1 from the empty store whose
    embedding is that ⟶₄ step's target, the table untouched. -/
theorem w_ce_bwd : ∃ e' σ', Step₂ (M1, Store.empty) (e', σ') ∧
    ((ιT m1.1, ⟨m1.2, L0⟩) : Config₄) = (ιT e', ⟨σ', L0⟩) :=
  ce_bwd w_ce_fwd M1 Store.empty L0 rfl

/-! ## triple₄_adequate at a decided run of N1 that reaches its ret. -/

set_option maxRecDepth 100000 in
/-- N1 from the empty store and table: fifteen ⟶₄ steps to its ret (alloc · store · newlock · the left INC's four · the right
    INC's four · the join · acquire · load · release). -/
theorem N1_runs : ∃ c, Steps₄ (N1, ⟨Store.empty ⊎ Store.empty ⊎ Store.empty, []⟩) c ∧ c.1 = .ret (c4 2) :=
  ⟨_, .step (.op rfl rfl) <| .step (.op rfl rfl) <| .step (.op rfl rfl) <|
    .step (.parL (.op rfl rfl)) <| .step (.parL (.op rfl rfl)) <| .step (.parL (.op rfl rfl)) <|
    .step (.parL (.op rfl rfl)) <|
    .step (.parR (.op rfl rfl)) <| .step (.parR (.op rfl rfl)) <| .step (.parR (.op rfl rfl)) <|
    .step (.parR (.op rfl rfl)) <|
    .step (.parDone rfl rfl) <|
    .step (.op rfl rfl) <| .step (.op rfl rfl) <| .step (.op rfl rfl) <| .refl _, rfl⟩

/-- **triple₄_adequate, closed:** N1_S at the empty table and the empty thread, shared and frame parts (glob_empty), read at the
    decided run: no fault there, and N1's ret evaluates to a value the postcondition names, the global state still admissible. -/
theorem w_triple₄_adequate : ∃ c, Steps₄ (N1, ⟨Store.empty ⊎ Store.empty ⊎ Store.empty, []⟩) c ∧ c.1 = .ret (c4 2) ∧
    ¬ Faults₄ c ∧ ∃ v σ' σS', Atom₄.eval (c4 2) = some v ∧ Glob I₁ σ' σS' Store.empty c.2.locks ∧
      c.2.σ = σ' ⊎ σS' ⊎ Store.empty ∧ ∃ w, v = c4 w := by
  obtain ⟨c, hs, hr⟩ := N1_runs
  have h := triple₄_adequate N1_S (L := []) (σ := Store.empty) (σS := Store.empty) (σF := Store.empty) rfl
    (glob_empty I₁) c hs
  exact ⟨c, hs, hr, h.1, h.2 _ hr⟩

/-! ## frame₄ at a lock-blind R that owns a live region; the framed triple read at N1's decided run beside R. -/

/-- R: the region at base 0, three cells of 0, whatever the lock table. -/
def R3 : Assn₄ := fun _ => RegionAt 0 3 (fun _ => 0)

/-- R3 is Stable: it does not read the table. -/
theorem R3_stable : Stable R3 := fun _ _ _ _ h => h

/-- R3's store: three cells allocated from the empty store, at base 0. -/
def σ3 : Store := ((opStep .alloc [.const (.int 3)] (Store.empty ⊎ Store.empty)).map Prod.snd).getD Store.empty

set_option maxRecDepth 100000 in
theorem alloc3 : opStep .alloc [.const (.int 3)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), σ3) := rfl

theorem σ3_ok : RegionAt 0 3 (fun _ => 0) σ3 ∧ Store.WF σ3 := by
  obtain ⟨v, σq, hop, -, hwf, p, hv, hR⟩ := alloc_axiom 3 (by decide) Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact VIRL2.wf_empty)
  rw [alloc3, Option.some.injEq, Prod.mk.injEq, Store.union_empty] at hop
  obtain ⟨h1, h2⟩ := hop
  rw [Store.union_empty] at hwf
  subst h2
  rw [← h1] at hv
  cases hv
  exact ⟨hR, hwf⟩

/-- The framed precondition is INHABITED at the empty table: the empty thread part beside R3's region. -/
theorem pre3 : sep₄ (fun _ σ => σ = Store.empty) R3 [] σ3 :=
  ⟨Store.empty, σ3, disj_empty_left σ3, (Store.empty_union σ3).symm, rfl, σ3_ok.1⟩

theorem glob3 : Glob I₁ σ3 Store.empty Store.empty [] := by
  refine ⟨disj_symm (disj_empty_left σ3), ?_, rfl, ?_⟩
  · rw [Store.union_empty]; exact disj_symm (disj_empty_left σ3)
  · rw [Store.union_empty, Store.union_empty]; exact σ3_ok.2

set_option maxRecDepth 100000 in
/-- N1 from σ3 (R3's region live; N1's alloc lands at base 3), the same fifteen ⟶₄ steps to its ret. -/
theorem N1_runs3 : ∃ c, Steps₄ (N1, ⟨σ3 ⊎ Store.empty ⊎ Store.empty, []⟩) c ∧ c.1 = .ret (c4 2) :=
  ⟨_, .step (.op rfl rfl) <| .step (.op rfl rfl) <| .step (.op rfl rfl) <|
    .step (.parL (.op rfl rfl)) <| .step (.parL (.op rfl rfl)) <| .step (.parL (.op rfl rfl)) <|
    .step (.parL (.op rfl rfl)) <|
    .step (.parR (.op rfl rfl)) <| .step (.parR (.op rfl rfl)) <| .step (.parR (.op rfl rfl)) <|
    .step (.parR (.op rfl rfl)) <|
    .step (.parDone rfl rfl) <|
    .step (.op rfl rfl) <| .step (.op rfl rfl) <| .step (.op rfl rfl) <| .refl _, rfl⟩

/-- **frame₄, closed:** R3 Stable (proved) and N1_S; the framed precondition inhabited at σ3; and the framed triple, read through
    triple₄_adequate at N1's decided run from σ3, reaches N1's ret with the thread's final fragment satisfying `Q v ∗ R3`. -/
theorem w_frame₄ : sep₄ (fun _ σ => σ = Store.empty) R3 [] σ3 ∧
    ∃ c, Steps₄ (N1, ⟨σ3 ⊎ Store.empty ⊎ Store.empty, []⟩) c ∧ c.1 = .ret (c4 2) ∧ ¬ Faults₄ c ∧
      ∃ v σ' σS', Atom₄.eval (c4 2) = some v ∧ Glob I₁ σ' σS' Store.empty c.2.locks ∧
        c.2.σ = σ' ⊎ σS' ⊎ Store.empty ∧ sep₄ (fun _ _ => ∃ w, v = c4 w) R3 c.2.locks σ' := by
  obtain ⟨c, hs, hr⟩ := N1_runs3
  have h := triple₄_adequate (frame₄ R3_stable N1_S) pre3 glob3 c hs
  exact ⟨pre3, c, hs, hr, h.1, h.2 _ hr⟩

end VIRL4.W671

#print axioms VIRL4.W671.w_ce_fwd
#print axioms VIRL4.W671.w_ce_bwd
#print axioms VIRL4.W671.w_triple₄_adequate
#print axioms VIRL4.W671.w_frame₄
