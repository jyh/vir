/-
  STATUS-vir row 1026 (PREDICTIONS-STEPS-CRC32-J): the premises of `crc32_x86j_steps` can be met: it is applied here to closed arguments,
  the call of ClosedCvj.lean's `crc32_x86j_reaches_at` (its block copied by a script; the theorem's premises are the same text).
-/
import Brownfield.ClosedCall
import Brownfield.S2B.FastCvj
import Brownfield.S2B.X86WitCrReaches
import Brownfield.S2B.X86WitZj
import Brownfield.S2B.X86CvjSteps

section
namespace Brownfield.S2BX.WitT
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.CC

closed_call Brownfield.S2BX.crc32_x86j_steps as crc32_x86j_steps_at from
  crc32_x86_reaches 0 2 gTCr p0Z 2 fnZ fgCr hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru clCru
    hgCr hbCr (ilen := ilen15) (base := base0) (C := CCr) (p := PCr) (L := layCr) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytesCr needMainCr needTblCr layCr_ok hcanonCr retcCr stubCr (s := cpuCr) driverCall_cr rfl hliveCr (by decide) (by decide)
  with hbyte := hbyteZ

end Brownfield.S2BX.WitT
end

#print axioms Brownfield.S2BX.WitT.crc32_x86j_steps_at
