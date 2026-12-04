/- Row 684 (O95, L1): a CLOSED witness for `den_iff_steps`, the L1 root that `chain_close.py` found applied nowhere
   (harness/HEADLINE-APPS-2026-12-03.md ADDENDUM 2). Both directions are applied at K5 (the fix at a function type, whose value
   is 55): forward, from K5's denotation to a run; backward, from K5's run to its denotation. -/
import VIRL1

namespace VIRL1.W684
open VIRL1 VIRL1.L1

/-- **den_iff_steps, forward, at K5:** 55 is in K5's denotation, so some run of K5 reaches a ret whose value is 55. -/
theorem w_den_iff_steps_fwd : ci 55 ∈ den K5 ∧ ∃ a, Steps K5 (.ret a) ∧ a.eval = some (ci 55) := by
  have hm : ci 55 ∈ den K5 := by rw [K5_meaning.2]; exact Part.mem_some _
  exact ⟨hm, den_iff_steps.mp hm⟩

/-- **den_iff_steps, backward, at K5:** K5's decided run (K5_run, 400 steps) puts 55 in its denotation. -/
theorem w_den_iff_steps_bwd : (∃ a, Steps K5 (.ret a) ∧ a.eval = some (ci 55)) ∧ ci 55 ∈ den K5 :=
  ⟨K5_meaning.1, den_iff_steps.mpr K5_meaning.1⟩

end VIRL1.W684

#print axioms VIRL1.W684.w_den_iff_steps_fwd
#print axioms VIRL1.W684.w_den_iff_steps_bwd
