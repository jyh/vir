/-
  STATUS-vir row 705 stage 3 (PREDICTIONS-SUDO-P1-SRC PR4): p1's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eUp'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as D6's SrcTypedUv. No ⟶₂ lemma about p1 is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcUp
import Brownfield.S2B.TransferUp

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem up_srcInRange_typed (size k fr ua : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUp size k), σ) :=
  ST.srcInRange_transfer σ (up_frag_eUp' size k fr ua) (up_frag_typed size k fr ua) (up_lowerT_link size k fr ua).symm
    (SRCP.unesc_p1_cv_srcInRange ua fr size k Lf σ hf hLf)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.up_srcInRange_typed
