/- Row 671 (O95, L1): CLOSED witnesses for `progress₁` and `preservation₁`, the two L1 headlines that nothing in the tree applies
   (the 2026-12-03 L1–L5 statement refuter pass, refuter C's K14). Every premise is proved; nothing is carried as a hypothesis.
   Each lands on its conclusion's MAIN side: progress₁ on the step (never the terminal escape), preservation₁ at a decided step. -/
import VIRL1

namespace VIRL1.W671
open VIRL1 VIRL1.L1

/-- K2's first step, decided by `stepFn`. -/
def K2' : Tm₁ := (stepFn K2).getD K2

theorem K2_stepFn : stepFn K2 = some K2' := rfl

/-- K5's first step, decided by `stepFn`. -/
def K5' : Tm₁ := (stepFn K5).getD K5

theorem K5_stepFn : stepFn K5 = some K5' := rfl

/-- **progress₁ at K2** (the divergent program): its premise is K2's closed typing, and its conclusion lands on the STEP side, the
    terminal side refuted. -/
theorem w_progress₁_K2 : ¬ K2.IsTerminal ∧ ∃ e', Step K2 e' := by
  have hT : ¬ K2.IsTerminal := by simp [K2, Tm.IsTerminal]
  exact ⟨hT, (progress₁ K2 K2_typed).resolve_left hT⟩

/-- **progress₁ at K5** (fix at a function-typed result), on the step side. -/
theorem w_progress₁_K5 : ¬ K5.IsTerminal ∧ ∃ e', Step K5 e' := by
  have hT : ¬ K5.IsTerminal := by simp [K5, Tm.IsTerminal]
  exact ⟨hT, (progress₁ K5 K5_typed).resolve_left hT⟩

/-- **preservation₁ at K2's decided step**: both premises proved (the step by `stepFn_sound`, the typing by `K2_typed`). -/
theorem w_preservation₁_K2 : Step K2 K2' ∧ HasType E₁ [] K2' tint :=
  ⟨stepFn_sound K2_stepFn, preservation₁ (stepFn_sound K2_stepFn) K2_typed⟩

/-- **preservation₁ at K5's decided step.** -/
theorem w_preservation₁_K5 : Step K5 K5' ∧ HasType E₁ [] K5' tint :=
  ⟨stepFn_sound K5_stepFn, preservation₁ (stepFn_sound K5_stepFn) K5_typed⟩

end VIRL1.W671

#print axioms VIRL1.W671.w_progress₁_K2
#print axioms VIRL1.W671.w_progress₁_K5
#print axioms VIRL1.W671.w_preservation₁_K2
#print axioms VIRL1.W671.w_preservation₁_K5
