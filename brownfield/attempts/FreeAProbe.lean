/- STATUS-vir row 521, step 3 (PREDICTIONS-TARGET-B3): where does the code's byte count stop at a free a? Not part of the library.
   Three `#reduce`s, each under bounded limits: the instruction count at a free a (P1), each instruction's size at a free a (P2),
   and the sizes at a = 5 (P3). Declared before its build: no error. -/
import Brownfield.X86Concrete

open VIRC VIRL1 VIRL2 Brownfield

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

#reduce fun a : Int => (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1).length
#reduce fun a : Int => (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1).map (S3.AI.size (Cu a))
#reduce (S3.allCode (Cu 5) (lower2T [] (eU 5) []).2 (lower2T [] (eU 5) []).1).map (S3.AI.size (Cu 5))
