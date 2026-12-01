/- MUTANT (CV8 (b)'s witness; added after red (a) ran and before its own run): `zrun` claiming the SPEC's value 0xd202ef8d at the
  zero table. T's run gives 0xff000000, so the decide must fail: ONE error, at the `decide` line (:12). It shows zrun's decide can
  fail, so its green in bf-188 is a reading of the run, not a vacuous check. -/
import Brownfield.RefuteCrc32V

namespace Brownfield.CRR
open VIRC VIRL1 VIRL2
open Brownfield.SR (wst)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem zrunMut : doneB64 (runIR 300 (.run (tl_crc32_v1 0 0 1 1) [] [], wst [0] 256)) (BitVec.ofNat 64 0xd202ef8d) = true := by decide

end Brownfield.CRR
