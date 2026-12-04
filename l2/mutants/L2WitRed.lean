/- Row 671 (O95, L2): the RED control for probes/L2Wit.lean. y5_closed's witness asked to land M1's run at the ret of 8 (M1
   returns 7). Expected: exactly ONE error, at the `exact M1_run` of `M1_run8`; `w_y5_closed8` then elaborates on it. -/
import VIRL2

namespace VIRL2.W671R
open VIRL1 VIRL2

theorem steps_of {n : Nat} {c : Config} {a : Atom₂} (h : (run₂ n c).1 = .ret a) : Steps₂ c (.ret a, (run₂ n c).2) :=
  Eq.mp (congrArg (Steps₂ c) (Prod.ext h rfl)) (run₂_steps n c)

theorem M1_run8 : (run₂ 20 (M1, Store.empty ⊎ Store.empty)).1 = .ret (ci 8) := by
  rw [Store.union_empty]; exact M1_run

theorem w_y5_closed8 : ∃ σ' v σq, Steps₂ (M1, Store.empty ⊎ Store.empty) (.ret (ci 8), σ') ∧ (ci 8 : Atom₂).eval = some v ∧
    σ' = σq ⊎ Store.empty ∧ Y5Post tint v σq := by
  have hy := y5_closed M1_typed Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact wf_empty)
  have hs := steps_of M1_run8
  obtain ⟨v, σq, hv, -, hσ, -, hQ⟩ := hy.2 _ _ hs
  exact ⟨_, v, σq, hs, hv, hσ, hQ⟩

end VIRL2.W671R
