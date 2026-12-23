/-
  STATUS-vir row 1024 (PREDICTIONS-STEPS-CARES-Z; written by probes/steps2/mk_kj_closed_z.py from row 1020's
  ClosedKjSteps.lean by substitution): the premises of `cares_count_x86j_steps_z` can be met: it is applied here to closed arguments,
  the call of ClosedKj.lean's `cares_count_x86j_value_reaches_at` (its block copied by a script; the theorem's premises are the same text).
-/
import Brownfield.ClosedCall
import Brownfield.S2B.FastKj
import Brownfield.S2B.X86WitKj
import Brownfield.S2B.X86KjStepsZ

section
namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)
open Brownfield.CK (cntK)
open Brownfield.CC

closed_call Brownfield.S2BX.cares_count_x86j_steps_z as cares_count_x86j_steps_z_at from
  cares_count_x86j_value p0Z 1 2 fnZ hz0Z hzLZ hzeroZ hnzZ hKZk hbyteZ σZ Store.empty regionZ dZ wfZu plZu
  clZu hnRZ (ilen := ilen15) (base := base0) (C := CKj) (p := PKj) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesKj
  needMainKj needTblKj layZ_ok hcanonKj retcKj stubKj (cpu := cpuZ) driverCall_z rfl hliveZ

end Brownfield.S2BX
end

#print axioms Brownfield.S2BX.cares_count_x86j_steps_z_at
