/- Row 684 (O95, L1): the RED control for probes/L1Wit3.lean. den_iff_steps forward at K5, asked for a run to 56 from the
   membership of 56 (K5's value is 55). Expected: exactly ONE error, in `red_den_iff_steps`. -/
import VIRL1

namespace VIRL1.W684R
open VIRL1 VIRL1.L1

theorem red_den_iff_steps : ∃ a, Steps K5 (.ret a) ∧ a.eval = some (ci 56) :=
  den_iff_steps.mp (by rw [K5_meaning.2]; exact Part.mem_some _)

end VIRL1.W684R

#print axioms VIRL1.W684R.red_den_iff_steps
