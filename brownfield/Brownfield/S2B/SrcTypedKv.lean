/-
  STATUS-vir row 722 cares_count stage 3 (PREDICTIONS-CARES-COUNT-SRC KR4): cares_count's S2B instance (the typed term
  compile_refines_noovf compiles) evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eKv'`,
  carried across the annotations by the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as the size function's
  SrcTypedZv. No ⟶₂ lemma about cares_count is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcKv
import Brownfield.S2B.TransferKv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem kv_srcInRange_typed (name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap name)] eTyK, σ) :=
  ST.srcInRange_transfer σ (kv_frag_eKv' name) (kv_frag_typed name) (kv_lowerT_link name).symm
    (SRCK.cares_count_cv_srcInRange name Ln σ hf hLn)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.kv_srcInRange_typed
