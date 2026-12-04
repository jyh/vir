/- Row 673 (O95, L4): a non-author refuter pass's LOW on `triple₄_adequate` (2026-12-03), WITNESSED. `Waits.parL`/`parR` accept
   a FINISHED side `ret a` for ANY atom, so a `par` whose left side waits on a held lock and whose right side is `ret (var 0)`
   (an atom that never evaluates, so the join can never fire) is a WAIT: BLOCKED, not `Faults₄`, and adequacy's "no fault" is
   silent on it. With the lock free, ONE step later the same `par` IS a `Faults₄` (the join is stuck and nothing waits).
   l4/DECLARATIONS-LEAN.md ADDENDUM 9 declares this. -/
import VIRL4

namespace VIRL4.W673
open VIRL1 VIRL2 VIRL4

/-- `par (let d ← acquire(ℓ₀) in ret ()) (ret x₀) in ret ()`: the right side is finished at an atom that never evaluates. -/
def PW : Tm₄ := .par t4unit t4unit (.letOp .acquire [lockv 0] t4cap (.ret unitv)) (.ret (v4 0)) (.ret unitv)

/-- After the left side's acquire: both sides finished, the right one at the non-evaluable atom. -/
def PJ : Tm₄ := .par t4unit t4unit (.ret unitv) (.ret (v4 0)) (.ret unitv)

/-- With lock 0 HELD, PW WAITS (Waits.parL, the finished right side accepted as it is). -/
theorem PW_waits : Waits PW ⟨Store.empty, [.held 0]⟩ := .parL (.acq rfl)

/-- …and it has no step. -/
theorem PW_no_step : ∀ c', ¬ Step₄ (PW, ⟨Store.empty, [.held 0]⟩) c' := by
  intro c' h
  unfold PW at h
  cases h with
  | parL h' =>
    cases h' with
    | op hvs hop =>
      have hl : Atom₄.evalL [lockv 0] = some [lockv 0] := rfl
      rw [hl] at hvs
      cases hvs
      simp [opStep₄, lockv] at hop
  | parR h' => cases h'

/-- **Blocked, so NOT a fault:** adequacy's "¬ Faults₄" holds here, and says nothing of a join that can never fire. -/
theorem w_PW_blocked : Blocked₄ (PW, ⟨Store.empty, [.held 0]⟩) ∧ ¬ Faults₄ (PW, ⟨Store.empty, [.held 0]⟩) :=
  ⟨⟨PW_no_step, PW_waits⟩, fun h => h.2.2 PW_waits⟩

/-- With lock 0 FREE, PW steps (the left side's acquire) to PJ, the lock now held. -/
theorem PW_step : Step₄ (PW, ⟨Store.empty, [.free 0]⟩) (PJ, ⟨Store.empty, [.held 0]⟩) := .parL (.op rfl rfl)

/-- **…and PJ IS a fault:** not terminal, no step (the join needs the right atom to evaluate), and nothing waits. -/
theorem w_PJ_faults : Faults₄ (PJ, ⟨Store.empty, [.held 0]⟩) := by
  refine ⟨fun h => h, ?_, ?_⟩
  · intro c' h
    unfold PJ at h
    cases h with
    | parL h' => cases h'
    | parR h' => cases h'
    | parDone _ h₂ => simp [v4, Atom₄.eval] at h₂
  · intro h
    unfold PJ at h
    cases h with
    | parBoth h₁ _ => cases h₁
    | parL h₁ => cases h₁
    | parR h₂ => cases h₂

end VIRL4.W673

#print axioms VIRL4.W673.w_PW_blocked
#print axioms VIRL4.W673.PW_step
#print axioms VIRL4.W673.w_PJ_faults
