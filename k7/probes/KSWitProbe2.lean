/-
  O95 compiler, STATUS-vir row 657 owed (b), the 156th head: the second PROBE before the k7 five's witnesses. The first
  (KSWitProbe, kswit-probe-001) printed stepT's checked code at ilen 15: 14,173 instructions, 193,531 bytes. This one asks
  whether the closed facts DEFLATE's witness needs are DECIDED by the kernel at that size (a sum over 14,173 sizes may recurse
  too deep), and the same facts for the router at 731 instructions. Each fact is its own declaration, so one failure does not
  hide another. Nothing here is a witness.
-/
import K7.DriverKS

open VIRL1 VIRL2 VIRC K5 S3 VIRDeflate VIRDeflate.Step

namespace KP2

abbrev TT : Table := (lower2T [tcap] stepT []).2
abbrev MT : WCode := (lower2T [tcap] stepT []).1
def CT : Ctx3 := ctxOf (fun _ => 15) TT MT 0x400000

-- the whole program's bytes, one kernel decision
set_option maxRecDepth 1000000 in
theorem bytesT : bytes CT (allCode CT TT MT) ≤ 200000 := by decide +kernel

-- the main code's bytes alone
set_option maxRecDepth 1000000 in
theorem bytesTM : bytes CT (gen CT (mainAddr CT) MT) ≤ 200000 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem stubT : (0x400023 : W) = 0x400000 + BitVec.ofNat 64 (bytes CT (stubHead CT)) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem needT : ∀ x ∈ TT, needW x.2 ≤ 16 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem needMT : needW MT ≤ 16 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem hTT : TT.length < 2 ^ 64 := by decide +kernel

abbrev TF : Table := (lower2T [tcap] VIRL3.F []).2
abbrev MF : WCode := (lower2T [tcap] VIRL3.F []).1
def CF : Ctx3 := ctxOf (fun _ => 15) TF MF 0x400000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesF : bytes CF (allCode CF TF MF) = 9882 := by decide

end KP2

#print axioms KP2.bytesT
#print axioms KP2.bytesTM
#print axioms KP2.stubT
#print axioms KP2.needT
#print axioms KP2.needMT
#print axioms KP2.hTT
#print axioms KP2.bytesF
