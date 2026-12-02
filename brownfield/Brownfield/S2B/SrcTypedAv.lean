/-
  STATUS-vir row 588 stage 3 (PREDICTIONS-ADLER-SRC): adler32_z's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eAv'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as row 586's SrcTypedUv. No ⟶₂ lemma about adler is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcAv
import Brownfield.S2B.TransferAv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem av_srcInRange_typed (adler len b : Int) (Lb : Nat) (σ : Store) (hb : σ.R.lookup b = some Lb) (hLb : Lb ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap b)] (eTyA adler len), σ) :=
  ST.srcInRange_transfer σ (av_frag_eAv' adler len b) (av_frag_typed adler len b) (av_lowerT_link adler len b).symm
    (SRCA.adler_cv_srcInRange adler b len Lb σ hb hLb)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.av_srcInRange_typed
