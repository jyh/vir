/-
  STATUS-vir row 593 stage 0a (PREDICTIONS-SUMCOPY-FCV0): sum_copy's `--cap-var --frame-cap` term (TL_sum_copy_fcv.lean, generated
  by T) elaborates, and meets compile_x86's source-side tests that do not depend on typing, at n = 5, OPEN over
  Γ₀ = [CAP_buf, CAP_src]: `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2`. Two controls. `Tm.wfB 1` FAILS, one cap short, so the `true` is
  not vacuous. And the ALLOC term (TL_sum_copy, T's default output) FAILS `Tm.ok2`, because S2-A excludes alloc and free
  ("regions come from the caller", Fragment2.lean): the frame step is what makes this term an S2 term. ⊢₂ is a later stage.
-/
import Brownfield.Lift
import Brownfield.TL_sum_copy
import Brownfield.TL_sum_copy_fcv
import VIRC.Fragment2

namespace Brownfield.SF
open VIRC VIRL1 VIRL2

def eSf (n : Int) : Tm₂ := raiseT (tl_sum_copy_fcv n)

theorem wf_sf : Tm.wfB 2 (eSf 5) = true := by decide +kernel
theorem fn_sf : Tm.fnOk (eSf 5) = true := by decide +kernel
theorem ok2_sf : Tm.ok2 (eSf 5) = true := by decide +kernel

/-- The control: with one Γ₀ slot, one cap variable is unbound. -/
theorem wf_sf_short : Tm.wfB 1 (eSf 5) = false := by decide +kernel

/-- The second control: the alloc term (T's default output, the frame step off) is not an S2 term. -/
theorem ok2_alloc : Tm.ok2 (raiseT (tl_sum_copy 0 5)) = false := by decide +kernel

end Brownfield.SF

#print axioms Brownfield.SF.wf_sf
#print axioms Brownfield.SF.fn_sf
#print axioms Brownfield.SF.ok2_sf
#print axioms Brownfield.SF.wf_sf_short
#print axioms Brownfield.SF.ok2_alloc
