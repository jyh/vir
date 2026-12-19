/-
  STATUS-vir row 991 (PREDICTIONS-TOTAL-OF): `crc32_x86_total` at X86WitCr's closed call (crc = 0, len = 2, the bytes 97 and 0, zlib's
  table). No source run is computed here: X86WitCr had to run the source 122 steps to have one; now the theorem gives it. The
  main side stands on X86WitCr's `okCr`, the word run with no reason to stop out of room.
-/
import Brownfield.S2B.X86WitCr
import Brownfield.S2B.X86CvTotal

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD
open Brownfield.CRS (crc32Val)

/-- **crc32_x86_totalCr.** The compiled program, called on these two bytes, REACHES a state with their CRC-32. -/
theorem crc32_x86_totalCr : ∃ σq mm ws m', (RegionAt p0Z 2 fnZ ∗ RegionAt gTCr 256 fgCr) σq ∧
    S3.R3 CCr PCr layCr (.done ws, m') (X86.runP PCr mm cpuCr) ∧
    VIRC.B.VRel (lower2T Γc (eTy 0 2) []).2 scaleLay (σq ⊎ Store.empty) cvTr
      (valOf (.const (.bits .w64 (crc32Val 0 fnZ p0Z (BitVec.ofInt 64 2).toNat)) : Atom₂)) ws := by
  obtain ⟨σq, mm, hR, -, ⟨ws, m', h3, hv⟩ | ⟨j, Wr, hW, hr, -⟩⟩ :=
    crc32_x86_total 0 2 gTCr p0Z 2 fnZ fgCr hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru clCru
      hgCr hbCr (ilen := ilen15) (base := base0) (C := CCr) (p := PCr) (L := layCr) rfl rfl (fun _ => (by decide : 1 ≤ 15))
      hbytesCr needMainCr needTblCr layCr_ok hcanonCr retcCr stubCr (s := cpuCr) driverCall_cr rfl hliveCr
  · exact ⟨σq, mm, ws, m', hR, h3, hv⟩
  · exact absurd hr (okRun_sound okCr j Wr hW)

end Brownfield.S2BX

#print axioms Brownfield.S2BX.crc32_x86_totalCr
