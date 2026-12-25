/- STATUS-vir row 524 (PREDICTIONS-TARGET-LAND LD1): land's code-size quantities at free a and b, on ilen15 and base0. Not part of
   the library. Declared before its build: no error. -/
import Brownfield.X86Concrete

open VIRC VIRL1 VIRL2 Brownfield

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option pp.deepTerms true

#reduce fun a b : Int => (S3.allCode (S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0)
  (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1).length
#reduce fun a b : Int => (S3.allCode (S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0)
  (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1).map
  (S3.AI.size (S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0))
#reduce (S3.allCode (S3.ctxOfU ilen15 (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1 base0)
  (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1).map
  (S3.AI.size (S3.ctxOfU ilen15 (lower2T [] (eL 1 1) []).2 (lower2T [] (eL 1 1) []).1 base0))
#reduce fun a b : Int => ((S3.allCode (S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0)
  (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1).map
  (S3.AI.size (S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0))).sum
#reduce fun a b : Int => S3.needW (lower2T [] (eL a b) []).1
#reduce fun a b : Int => (lower2T [] (eL a b) []).2.map (fun x => S3.needW x.2)
#reduce fun a b : Int => (lower2T [] (eL a b) []).2.length
#reduce fun a b : Int => S3.bytes (S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0)
  (S3.stubHead (S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0))
