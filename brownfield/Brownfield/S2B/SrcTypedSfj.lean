/-
  [row 743 stage 3, PREDICTIONS-HARDENED-SJ-2: DERIVED from SrcTypedSf.lean by tools/mk_sumcopy_fcvj_s3.py for the HARDENED sum_copy; renames only]
  STATUS-vir row 596 stage 3 (PREDICTIONS-SUMCOPY-SRC SC4): sum_copy's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eSf'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as strlcpy's SrcTypedSv. No ⟶₂ lemma about sum_copy is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcSfj
import Brownfield.S2B.TransferSfj

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem sfj_srcInRange_typed (n pb p : Int) (σ : Store) :
    SrcInRange (instL 0 [.const (.cap pb), .const (.cap p)] (eTySfj n), σ) :=
  ST.srcInRange_transfer σ (sfj_frag_eSf' n pb p) (sfj_frag_typed n pb p) (sfj_lowerT_link n pb p).symm
    (SRCSFJ.sfj_srcInRange pb p n σ)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.sfj_srcInRange_typed
