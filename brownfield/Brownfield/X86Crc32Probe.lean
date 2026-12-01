/-
  STATUS-vir row 562 (PREDICTIONS-CRC32-X86 PX1): compile_x86's source-side S2 test for zlib crc32_z's two L2 terms (CRO's, the
  original; CM's, the probed), decided at one tuple (crc, b, len, g) = (0, 0, 1, 1). A price input: it proves nothing about the x86
  edge. The control: the same test on the same term FAILS at a crc outside [−2⁶³, 2⁶³) (S2's C4), so the `true`s are not vacuous.
-/
import Brownfield.GreenCrc32Orig
import Brownfield.GreenCrc32MC
import VIRC.Fragment2

namespace Brownfield.CX
open VIRC VIRL1 VIRL2

theorem ok2_crc : Tm.ok2 (CRO.eCrc 0 0 1 1) = true := by decide +kernel
theorem ok2_mcj : Tm.ok2 (CM.eCrcM 0 0 1 1) = true := by decide +kernel
theorem fr2_crc : Fragment2.ok (CRO.eCrc 0 0 1 1) = true := by decide +kernel
theorem fr2_mcj : Fragment2.ok (CM.eCrcM 0 0 1 1) = true := by decide +kernel

/-- The control: crc = 2⁶³ is outside S2's range, so the test rejects the same term. -/
theorem fr2_crc_big : Fragment2.ok (CRO.eCrc 9223372036854775808 0 1 1) = false := by decide +kernel

end Brownfield.CX

#print axioms Brownfield.CX.fr2_crc
#print axioms Brownfield.CX.fr2_mcj
#print axioms Brownfield.CX.fr2_crc_big
