/-
  STATUS-vir row 596 stage 3 (PREDICTIONS-SUMCOPY-SRC SC4): sum_copy's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eSf'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as strlcpy's SrcTypedSv. No ⟶₂ lemma about sum_copy is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcSf
import Brownfield.S2B.TransferSf

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem sf_srcInRange_typed (n pb p : Int) (σ : Store) :
    SrcInRange (instL 0 [.const (.cap pb), .const (.cap p)] (eTyF n), σ) :=
  ST.srcInRange_transfer σ (sf_frag_eSf' n pb p) (sf_frag_typed n pb p) (sf_lowerT_link n pb p).symm
    (SRCF.sf_srcInRange pb p n σ)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.sf_srcInRange_typed
