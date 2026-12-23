/- STATUS-vir row 521, step 3b (PREDICTIONS-TARGET-B4): the free-a byte count at the probe's own transparency. Not part of the
   library. bf-070's lists printed elided; here they print in full (P2, P3), with their sums (P4, P5), and the equation is
   closed by `with_unfolding_all rfl` (P6). Declared before its build: no error. -/
import Brownfield.X86Concrete

open VIRC VIRL1 VIRL2 Brownfield

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option pp.deepTerms true

#reduce fun a : Int => (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1).map (S3.AI.size (Cu a))
#reduce (S3.allCode (Cu 5) (lower2T [] (eU 5) []).2 (lower2T [] (eU 5) []).1).map (S3.AI.size (Cu 5))
#reduce fun a : Int => ((S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1).map (S3.AI.size (Cu a))).sum
#reduce ((S3.allCode (Cu 5) (lower2T [] (eU 5) []).2 (lower2T [] (eU 5) []).1).map (S3.AI.size (Cu 5))).sum

namespace Brownfield

theorem bytes_u_all (a : Int) :
    S3.bytes (Cu a) (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) = 1274 := by
  with_unfolding_all rfl

end Brownfield

#print axioms Brownfield.bytes_u_all
