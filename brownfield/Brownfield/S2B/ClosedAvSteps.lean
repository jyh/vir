/-
  STATUS-vir row 996 (PREDICTIONS-STEPS-ADLER): the premises of `adler32_x86_steps` can be met: it is applied here to closed arguments,
  the call of ClosedAv.lean's `adler_x86_reaches_at` (its block copied by a script; the theorem's premises are the same text).
-/
import Brownfield.ClosedCall
import Brownfield.S2B.FastAv
import Brownfield.S2B.X86WitAd
import Brownfield.S2B.X86AvSteps

section
namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.CC

closed_call Brownfield.S2BX.adler32_x86_steps as adler32_x86_steps_at from
  adler_x86 1 p0Z 2 2 fnZ haRAd hlRAd hlenAd hLAd hb0Ad σZ Store.empty regionZ dZ wfZu plZu clZu hnRZ
  (ilen := ilen15) (base := base0) (C := CAd) (p := PAd) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesAd
  needMainAd needTblAd layZ_ok hcanonAd retcZ stubAd (cpu := cpuZ) driverCall_z rfl hliveZ aAd (run₂ NAd cAd).2 wAd
  stepsAd evAd

end Brownfield.S2BX
end

#print axioms Brownfield.S2BX.adler32_x86_steps_at
