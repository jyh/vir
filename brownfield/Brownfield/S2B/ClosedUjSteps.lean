/-
  STATUS-vir row 1017 (PREDICTIONS-STEPS-UNESC): the premises of `unesc_x86j_steps` can be met: it is applied here to closed arguments,
  the call of ClosedUj.lean's `unesc_x86j_reaches_at` (its block copied by a script; the theorem's premises are the same text).
-/
import Brownfield.ClosedCall
import Brownfield.S2B.FastUj
import Brownfield.S2B.X86WitUnj
import Brownfield.S2B.X86UjSteps
import Brownfield.S2B.OutGroundUnj

section
namespace Brownfield.S2BXJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.SD (Seg joinS)
open Brownfield.SU (allU)
open Brownfield.SP1 (NoBug)
open Brownfield.S2BX
open Brownfield.CC

closed_call Brownfield.S2BX.unesc_x86j_steps as unesc_x86j_steps_at from
  unesc_x86j pbSc p0Z 4 1 16 2 gSc fnZ [1] hdsRSt kRUn szUn kUn neUn segUn hbyteZ σSc Store.empty regionSc dSc wfScu plScu
  clScu hsRSc hbRSc (ilen := ilen15) (base := base0) (C := CUnj) (p := PUnj) (Ly := laySc) rfl rfl
  (fun _ => (by decide : 1 ≤ 15)) hbytesUnj needMainUnj needTblUnj laySc_ok hcanonUnj retcSc stubUnj (cpu := cpuSt) driverCall_st
  rfl hliveSc aUnj (run₂ NUnj cUnj).2 wUnj stepsUnj evUnj

end Brownfield.S2BXJ
end

#print axioms Brownfield.S2BXJ.unesc_x86j_steps_at
