/-
  STATUS-vir row 573 stage 3 (PREDICTIONS-S2B-SRC-B SB3): crc32_z's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 2's fact about `eCv'`, carried across the annotations by
  the generic `srcInRange_transfer` and row 572's one-`lowerT` link. No ⟶₂ lemma about crc32 is added here.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcCv
import Brownfield.S2B.TransferCv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2 Brownfield.S2BT

theorem cv_srcInRange_typed (crc len g b : Int) (σ : Store) (hB : (BitVec.ofInt 64 len).toNat ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len), σ) :=
  ST.srcInRange_transfer σ (cv_frag_eCv' crc len g b) (cv_frag_typed crc len g b) (cv_lowerT_link crc len g b).symm
    (SRC.crc32_cv_srcInRange crc len b g σ hB)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.cv_srcInRange_typed
