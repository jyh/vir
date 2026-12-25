/-
  STATUS-vir row 722 cares_encode_fixed stage 3 (PREDICTIONS-CARES-ENCODE-FIXED-SRC FR4): the writer's S2B instance (the typed
  term compile_refines_noovf compiles) evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eFv'`,
  carried across the annotations by the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as cares_count's
  SrcTypedKv. No ⟶₂ lemma about the writer is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcFv
import Brownfield.S2B.TransferFv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem fv_srcInRange_typed (name q0 : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln)
    (hLn : Ln ≤ 2 ^ 60) : SrcInRange (instL 0 [.const (.cap name), .const (.cap q0)] eTyE, σ) :=
  ST.srcInRange_transfer σ (fv_frag_eFv' name q0) (fv_frag_typed name q0) (fv_lowerT_link name q0).symm
    (SRCE.cares_fixed_cv_srcInRange q0 name Ln σ hf hLn)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.fv_srcInRange_typed
