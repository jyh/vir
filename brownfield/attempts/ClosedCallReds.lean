import Brownfield.S2B.ClosedSv

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.CC

/-- laySc with 49 words of ENV. -/
def short : S3.Lay3 := { laySc with envLo := laySc.env0 - 8 * 49 }
def enough : S3.Lay3 := { laySc with envLo := laySc.env0 - 8 * 50 }

/-! CX1: one word short; every other fact about the layout is assumed, so that only the room can fail. One error, at hEnv. -/
closed_call Brownfield.S2BX.strlcpy_x86_fast as cx1 from
  strlcpy_x86 pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CSt) (p := PSt) (Ly := short) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesSt (by sorry) (by sorry) (by sorry) hcanonSt (by sorry) (by sorry) (cpu := cpuSt) (by sorry) rfl (by sorry)

/-! The same with the 50 words that it needs: no error. -/
closed_call Brownfield.S2BX.strlcpy_x86_fast as cx1ok from
  strlcpy_x86 pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CSt) (p := PSt) (Ly := enough) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesSt (by sorry) (by sorry) (by sorry) hcanonSt (by sorry) (by sorry) (cpu := cpuSt) (by sorry) rfl (by sorry)

/-! CX2: the old program's context, by hand. -/
example := strlcpy_x86_fast pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CSt) (p := PSt) (Ly := laySc) rfl

/-! CX3: the text's end at place 0, where the byte is 97. And at place 1, where it is. -/
theorem cx3 : BitVec.ofInt 8 (fnZ (p0Z + 0)) = 0 := by decide
theorem cx3ok : BitVec.ofInt 8 (fnZ (p0Z + 1)) = 0 := by decide

#eval (laySc.env0.toNat - laySc.envLo.toNat, laySc.rsp0.toNat + 8 - laySc.stkLo.toNat)
end Brownfield.S2BX
