/-
  STATUS-vir row 1012 (PREDICTIONS-STEPS-STRLCPY-Z; written by probes/steps2/mk_sv_steps_z_read.py from row 1009's
  ClosedSvSteps.lean by substitution, after the non-author read, F5): the premises of `strlcpy_x86_steps_z` can be met: it is applied here to closed arguments,
  the call of ClosedSv.lean's `strlcpy_x86_reaches_at` (its block copied by a script; the theorem's premises are the same text).
-/
import Brownfield.ClosedCall
import Brownfield.S2B.FastSv
import Brownfield.S2B.X86WitSt
import Brownfield.S2B.X86SvStepsZ

section
namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.CC

closed_call Brownfield.S2BX.strlcpy_x86_steps_z as strlcpy_x86_steps_z_at from
  strlcpy_x86 pbSc p0Z 4 2 16 fnZ gSc 1 hdsRSt hdsSt hz0Z hzLZ hzeroZ hnzZ σSc Store.empty regionSc dSc wfScu
  plScu clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CSt) (p := PSt) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesSt needMainSt needTblSt laySc_ok hcanonSt retcSc stubSt (cpu := cpuSt) driverCall_st
  rfl hliveSc aSt (run₂ NSt cSt).2 wSt stepsSt evSt

end Brownfield.S2BX
end

#print axioms Brownfield.S2BX.strlcpy_x86_steps_z_at
