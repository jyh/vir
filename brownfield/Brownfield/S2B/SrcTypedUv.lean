/-
  STATUS-vir row 586 stage 3 (PREDICTIONS-SUDO-D6-SRC UR4): D6's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eUv'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as strlcpy's SrcTypedSv. No ⟶₂ lemma about D6 is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcUv
import Brownfield.S2B.TransferUv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem uv_srcInRange_typed (size k fr ua : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ) :=
  ST.srcInRange_transfer σ (uv_frag_eUv' size k fr ua) (uv_frag_typed size k fr ua) (uv_lowerT_link size k fr ua).symm
    (SRCU.unesc_cv_srcInRange ua fr size k Lf σ hf hLf)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.uv_srcInRange_typed
