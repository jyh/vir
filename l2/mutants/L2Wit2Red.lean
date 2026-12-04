/- Row 672 (O95, L2): the RED control for probes/L2Wit2.lean. The capability-returning program CA asked to be typed at int
   (it returns its capability, so only tcap types it). Expected: exactly ONE error, in `red_CA_typed`. -/
import VIRL2

namespace VIRL2.W672R
open VIRL1 VIRL2

def CA : Tm₂ := .letOp .alloc [ci 2] tcap (.ret (vr 0))

theorem red_CA_typed : HasType₂ [] [] CA tint := by
  unfold CA
  refine .alloc .int (.retCap rfl ⟨rfl, fun m hm => ?_⟩)
  rcases m with _ | m
  · exact absurd rfl hm
  · simp

end VIRL2.W672R
