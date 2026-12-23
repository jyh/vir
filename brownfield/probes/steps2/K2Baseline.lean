/-
  STATUS-vir row 1025 (PRICE-STEPS-ADLER-J), route step 2, a baseline built before any claim of the hardened term: StepsCheck2K's
  checker accepts row 996's 31 claims on adler32_z's PLAIN term (X86AvSteps.lean's `avT2` in `avP2`), which has no let-block, so
  there `chkK2` must take what `chk2` took. Run from brownfield/ (logged-build.sh).
-/
import Brownfield.StepsCheck2K
import Brownfield.S2B.X86AvSteps

namespace Brownfield.P1025B
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX

set_option maxRecDepth 200000 in
/-- The new checker accepts row 996's table on the plain term. -/
theorem av_labelsK2 (adler len : Int) : NS2K.labelsK2 avP2 (avWBody adler len) avP2.T 0 = true := by by_kernel

end Brownfield.P1025B

#print axioms Brownfield.P1025B.av_labelsK2
