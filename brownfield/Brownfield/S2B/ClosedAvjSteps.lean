/-
  STATUS-vir row 1025 (PREDICTIONS-STEPS-ADLER-J): the premises of `adler32_x86j_steps` can be met: it is applied here to closed arguments,
  the call of ClosedAvj.lean's `adler_x86j_reaches_at` (its block copied by a script; the theorem's premises are the same text).
-/
import Brownfield.ClosedCall
import Brownfield.S2B.FastAvj
import Brownfield.S2B.X86WitAdj
import Brownfield.S2B.X86AvjSteps

section
namespace Brownfield.S2BXJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.S2BX
open Brownfield.CC

closed_call Brownfield.S2BX.adler32_x86j_steps as adler32_x86j_steps_at from
  adler_x86j 1 p0Z 2 2 fnZ hbyteZ haRAd hlRAd hlenAd hLAd hb0Ad σZ Store.empty regionZ dZ wfZu plZu clZu hnRZ
  (ilen := ilen15) (base := base0) (C := CAdj) (p := PAdj) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesAdj
  needMainAdj needTblAdj layZ_ok hcanonAdj retcZ stubAdj (cpu := cpuZ) driverCall_z rfl hliveZ aAdj (run₂ NAdj cAdj).2 wAdj
  stepsAdj evAdj

end Brownfield.S2BXJ
end

#print axioms Brownfield.S2BXJ.adler32_x86j_steps_at
