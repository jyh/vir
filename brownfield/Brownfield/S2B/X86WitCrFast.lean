/-
  STATUS-vir row 994 (PREDICTIONS-FIELD-READS): `crc32_x86_fast` at one closed call, so that its premises are known to be met: the store, the layout and the start
  state of X86WitCrReaches.lean (crc = 0, the bytes 97 and 0), and the new program's own size, demand on BUF and addresses. The number here is 4,050.
  The facts about the code are that file's text with the new program in place of the old one.
-/
import Brownfield.S2B.X86WitCrReaches
import Brownfield.S2B.X86CvFast

namespace Brownfield.S2BX.WitT
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

def CFa : S3.Ctx3 := S3.ctxOfU ilen15 (fTbl 0 2) (fMain 0 2) base0
def PFa : X86.Program := S3.lower3u ilen15 (fTbl 0 2) (fMain 0 2) base0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytesFa_eq : S3.bytes CFa (S3.allCode CFa (fTbl 0 2) (fMain 0 2)) = 44795 := by
  decide +kernel

theorem bytesFa_lt : S3.bytes CFa (S3.allCode CFa (fTbl 0 2) (fMain 0 2)) < 2 ^ 40 := by
  rw [bytesFa_eq]; decide

theorem hbytesFa : S3.bytes CFa (S3.allCode CFa (fTbl 0 2) (fMain 0 2)) < 2 ^ 64 :=
  Nat.lt_trans bytesFa_lt (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needMainFa : S3.needW (fMain 0 2) ≤ layCr.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTblFa : ∀ x ∈ (fTbl 0 2), S3.needW x.2 ≤ layCr.bufN := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem stubFa : layCr.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CFa (S3.stubHead CFa)) := by decide +kernel

theorem hcanonFa : ∀ x i, PFa.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CFa base0 (S3.allCode CFa (fTbl 0 2) (fMain 0 2)) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesFa_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- **crc32_x86_fastCr.** The new program, called on these two bytes, reaches a state with their CRC-32 within the bound. -/
def crc32_x86_fastCr :=
  crc32_x86_fast 0 2 gTCr p0Z 2 fnZ fgCr hcrcCr hlenRCr hlenCr hinitCr σCr Store.empty regionCr dCr wfCru plCru clCru
    hgCr hbCr (ilen := ilen15) (base := base0) (C := CFa) (p := PFa) (L := layCr) rfl rfl (fun _ => (by decide : 1 ≤ 15))
    hbytesFa needMainFa needTblFa layCr_ok hcanonFa retcCr stubFa (s := cpuCr) driverCall_cr rfl hliveCr (by decide) (by decide)

theorem boundFa : 3458 + 296 * (BitVec.ofInt 64 2).toNat = 4050 := by decide

end Brownfield.S2BX.WitT

#check @Brownfield.S2BX.WitT.crc32_x86_fastCr
#print axioms Brownfield.S2BX.WitT.crc32_x86_fastCr
