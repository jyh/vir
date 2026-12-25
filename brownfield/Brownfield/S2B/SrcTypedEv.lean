/-
  STATUS-vir row 722 cares_encode stage 3 (PREDICTIONS-CARES-ENCODE-SRC WR4): the 1.11.0 writer's S2B instance (the typed term
  compile_refines_noovf compiles) evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eEv'`,
  carried across the annotations by the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as SrcTypedFv
  (tools/mk_cares_encode_src.py). No ⟶₂ lemma about the writer is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcEv
import Brownfield.S2B.TransferEv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem wv_srcInRange_typed (name q0 : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln)
    (hLn : Ln ≤ 2 ^ 60) : SrcInRange (instL 0 [.const (.cap name), .const (.cap q0)] eTyW, σ) :=
  ST.srcInRange_transfer σ (wv_frag_eEv' name q0) (wv_frag_typed name q0) (wv_lowerT_link name q0).symm
    (SRCW.cares_p1_cv_srcInRange q0 name Ln σ hf hLn)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.wv_srcInRange_typed
