/-
  [row 750 crc32 stages 1-3, PREDICTIONS-HARDENED-CJ-1: DERIVED from SrcTyped.lean by token renames (tools/mk_crc32_cvj_s123.py) for the HARDENED (`--cap-var --poison-join`) term]
  STATUS-vir row 573 stage 3 (PREDICTIONS-S2B-SRC-B SB3): crc32_z's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 2's fact about `eCvj'`, carried across the annotations by
  the generic `srcInRange_transfer` and row 572's one-`lowerT` link. No ⟶₂ lemma about crc32 is added here.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcCvj
import Brownfield.S2B.TransferCvj

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2 Brownfield.S2BT

theorem cvj_srcInRange_typed (crc len g b : Int) (σ : Store) (hB : (BitVec.ofInt 64 len).toNat ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len), σ) :=
  ST.srcInRange_transfer σ (cvj_frag_eCvj' crc len g b) (cvj_frag_typed crc len g b) (cvj_lowerT_link crc len g b).symm
    (SRCJ.crc32_cvj_srcInRange crc len b g σ hB)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.cvj_srcInRange_typed
