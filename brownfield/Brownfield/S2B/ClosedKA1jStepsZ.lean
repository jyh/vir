/-
  STATUS-vir row 1030 (PREDICTIONS-STEPS-CARES-PA-Z; written by probes/steps2/mk_kj_closed_z.py from row 1022's
  ClosedKA1jSteps.lean by substitution): the premises of `cares_count_a1_x86j_steps_z` can be met: it is applied here to closed arguments,
  the call of ClosedKA1j.lean's `cares_count_a1_x86j_value_reaches_at` (its block copied by a script; the theorem's premises are the same text).
-/
import Brownfield.ClosedCall
import Brownfield.S2B.FastKA1j
import Brownfield.S2B.X86WitKA1j
import Brownfield.S2B.X86KA1jStepsZ

section
namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)
open Brownfield.CRA1 (cntA1)
open Brownfield.CC

closed_call Brownfield.S2BX.cares_count_a1_x86j_steps_z as cares_count_a1_x86j_steps_z_at from
  cares_count_a1_x86j_value p0Z 1 2 fnZ hz0Z hzLZ hzeroZ hnzZ hKA1Zk hbyteZ σZ Store.empty regionZ dZ wfZu plZu
  clZu hnRZ (ilen := ilen15) (base := base0) (C := CKA1j) (p := PKA1j) (Ly := layZ) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesKA1j
  needMainKA1j needTblKA1j layZ_ok hcanonKA1j retcKA1j stubKA1j (cpu := cpuZ) driverCall_z rfl hliveZ

end Brownfield.S2BX
end

#print axioms Brownfield.S2BX.cares_count_a1_x86j_steps_z_at
