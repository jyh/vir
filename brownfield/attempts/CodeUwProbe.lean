/-
  STATUS-vir row 830 (PRICE-UNESC-W-X86-WITNESS step C; declared probe, NOT of record): the W twin's x86 CODE FACTS, CodeWj's
  form (row 805) re-aimed at `eTyUw`, which has NO parameters: one closed program, so each fact holds for every store at
  ilen15 and base0. (1) The buffer needs by `#eval` over the word program (no ctxOfU, so no address is forced); (2) the bytes
  under 2 ^ 40 by BytesBound's structural bound (`decide +kernel`, the default heartbeats), hence `hbytes` and `hcanon`;
  (3) the needs at most 59 (the whole's figure, a guess the `#eval` checks).
  DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS, not addresses.
-/
import Brownfield.S2B.BytesBound
import Brownfield.S2B.X86OutUw

namespace Brownfield.BBU
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BX Brownfield.BB

def CUw : S3.Ctx3 :=
  S3.ctxOfU ilen15 (lower2T Γuw eTyUw []).2 (lower2T Γuw eTyUw []).1 base0

theorem hCUw : ∀ o, CUw.ilen o ≤ 15 := fun _ => Nat.le_refl _

set_option maxRecDepth 200000 in
/-- The bound, decided by the kernel: arithmetic over the word program, no instruction list. -/
theorem boundUw_lt :
    S3.bytes CUw (S3.entryStub (S3.mainAddr CUw) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes)
      + gszB CUw (lower2T Γuw eTyUw []).1
      + ((lower2T Γuw eTyUw []).2.zipIdx.map fun p => gszB CUw p.1.2).sum < 2 ^ 40 := by
  decide +kernel

theorem bytesUw_lt : S3.bytes CUw (S3.allCode CUw (lower2T Γuw eTyUw []).2 (lower2T Γuw eTyUw []).1) < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (bytes_allCode_le hCUw _ _) boundUw_lt

theorem hbytesUw : S3.bytes CUw (S3.allCode CUw (lower2T Γuw eTyUw []).2 (lower2T Γuw eTyUw []).1) < 2 ^ 64 :=
  Nat.lt_trans bytesUw_lt (by decide)

def PUw : X86.Program :=
  S3.lower3u ilen15 (lower2T Γuw eTyUw []).2 (lower2T Γuw eTyUw []).1 base0

theorem hcanonUw : ∀ x i, PUw.at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm CUw base0 (S3.allCode CUw (lower2T Γuw eTyUw []).2 (lower2T Γuw eTyUw []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have hb := bytesUw_lt
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

set_option maxRecDepth 200000 in
theorem needMainUw : S3.needW (lower2T Γuw eTyUw []).1 ≤ 59 := by decide +kernel

set_option maxRecDepth 200000 in
theorem needTblUw : ∀ x ∈ (lower2T Γuw eTyUw []).2, S3.needW x.2 ≤ 59 := by decide +kernel

end Brownfield.BBU

open Brownfield.BBU VIRC Brownfield.S2BS in
#eval (S3.needW (lower2T Γuw eTyUw []).1, (lower2T Γuw eTyUw []).2.map fun x => S3.needW x.2,
  (lower2T Γuw eTyUw []).2.length)

#print axioms Brownfield.BBU.boundUw_lt
#print axioms Brownfield.BBU.hbytesUw
#print axioms Brownfield.BBU.hcanonUw
#print axioms Brownfield.BBU.needMainUw
#print axioms Brownfield.BBU.needTblUw
