/- STATUS-vir row 521, step 1 (PREDICTIONS-TARGET-B1): can the kernel evaluate u32_add's code-size premises for one concrete
   instance (a = 5, ilen 15, base 0x400000)? Not part of the library. The red is the FALSE bound `< 16`: `decide` can refute it only
   by computing the byte count. Declared before its build (bf-062): exactly one error, that one. -/
import Brownfield.TypedProbe
import S3.Proved

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

def ilen15 : X86.Op → Nat := fun _ => 15
def base0 : W := 0x400000
abbrev tblU : Table := (lower2T [] (eU 5) []).2
abbrev mainU : WCode := (lower2T [] (eU 5) []).1
abbrev CU : S3.Ctx3 := S3.ctxOfU ilen15 tblU mainU base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The RED: a false bound, refutable only by computing the bytes. -/
theorem hb_red : S3.bytes CU (S3.allCode CU tblU mainU) < 16 := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem hb_green : S3.bytes CU (S3.allCode CU tblU mainU) < 2 ^ 64 := by decide

end Brownfield

#reduce Brownfield.tblU.length
#reduce S3.needW Brownfield.mainU
#reduce S3.bytes Brownfield.CU (S3.allCode Brownfield.CU Brownfield.tblU Brownfield.mainU)
#print axioms Brownfield.hb_green
