/-
  STATUS-vir row 992 (PREDICTIONS-STEPS-CRC32): `crc32_x86_steps` at one closed call, so that its premises are known to be met: the store, the layout and the
  start state of X86WitCrReaches.lean (crc = 0, the bytes 97 and 0). For these two bytes the number is 24,125.
-/
import Brownfield.S2B.X86WitCrReaches
import Brownfield.S2B.X86CvSteps

namespace Brownfield.S2BX.WitT
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-- **crc32_x86_stepsCr.** The compiled program, called on these two bytes, reaches a state with their CRC-32 within the bound. -/
def crc32_x86_stepsCr :=
  crc32_x86_steps 0 2 gTCr p0Z 2 fnZ fgCr hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru clCru
    hgCr hbCr (ilen := ilen15) (base := base0) (C := CCr) (p := PCr) (L := layCr) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytesCr needMainCr needTblCr layCr_ok hcanonCr retcCr stubCr (s := cpuCr) driverCall_cr rfl hliveCr (by decide) (by decide)

theorem boundCr : 22247 + 939 * (BitVec.ofInt 64 2).toNat = 24125 := by decide

end Brownfield.S2BX.WitT

#check @Brownfield.S2BX.WitT.crc32_x86_stepsCr
#print axioms Brownfield.S2BX.WitT.crc32_x86_stepsCr
#print axioms Brownfield.S2BX.WitT.boundCr
