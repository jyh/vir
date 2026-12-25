/-
  STATUS-vir row 600 stage 3 (PREDICTIONS-M2-SRC MR4): m2's S2B instance (the typed term compile_refines_noovf compiles) evaluates
  in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eMv'`, carried across the annotations by the generic
  `srcInRange_transfer` and stage 2's one-`lowerT` link, as D6's SrcTypedUv. No ⟶₂ lemma about m2 is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcMv
import Brownfield.S2B.TransferMv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem mv_srcInRange_typed (size fr ua : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyM size), σ) :=
  ST.srcInRange_transfer σ (mv_frag_eMv' size fr ua) (mv_frag_typed size fr ua) (mv_lowerT_link size fr ua).symm
    (SRCM.unesc_m2_cv_srcInRange ua fr size Lf σ hf hLf)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.mv_srcInRange_typed
