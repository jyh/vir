/- Row 673 (O95, L4): the RED control for probes/L4Wit2.lean. The claim that PW, with lock 0 held, does NOT wait (so that
   adequacy's "no fault" would speak of it). Expected: exactly ONE error, in `red_PW_not_waits`: its case analysis leaves the
   parL case (the waiting left side) open. -/
import VIRL4

namespace VIRL4.W673R
open VIRL1 VIRL2 VIRL4

def PW : Tm₄ := .par t4unit t4unit (.letOp .acquire [lockv 0] t4cap (.ret unitv)) (.ret (v4 0)) (.ret unitv)

theorem red_PW_not_waits : ¬ Waits PW ⟨Store.empty, [.held 0]⟩ := by
  intro h
  unfold PW at h
  cases h with
  | parBoth h₁ h₂ => cases h₂

end VIRL4.W673R
