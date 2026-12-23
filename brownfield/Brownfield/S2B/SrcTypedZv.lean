/-
  STATUS-vir row 722 stage 3 (PREDICTIONS-CARES-SIZE-SRC ZR4): cares_size_fixed's S2B instance (the typed term
  compile_refines_noovf compiles) evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eZv'`,
  carried across the annotations by the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as p1's SrcTypedUp. No ⟶₂
  lemma about cares_size_fixed is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcZv
import Brownfield.S2B.TransferZv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem zv_srcInRange_typed (name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap name)] eTyZ, σ) :=
  ST.srcInRange_transfer σ (zv_frag_eZv' name) (zv_frag_typed name) (zv_lowerT_link name).symm
    (SRCZ.cares_size_cv_srcInRange name Ln σ hf hLn)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.zv_srcInRange_typed
