/- STATUS-vir row 526 (PREDICTIONS-TARGET-LAND11 L11a): the RED, built before the library file. Not part of the library. land's
   byte count at a = b = 1 stated one LESS than the probe's sum (bf-078: 13280), so `decide` must refute it. Declared before its
   build: exactly that 1 error. -/
import Brownfield.X86Witness

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytes11_mut :
    S3.bytes (S3.ctxOfU ilen15 (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1 base0)
      (S3.allCode (S3.ctxOfU ilen15 (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1 base0)
        (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1) = 13279 := by
  decide

end Brownfield
