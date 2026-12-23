/-
  [row 734 stage 3, PREDICTIONS-HARDENED-ZV-2: DERIVED from SrcTypedZv.lean by exact renames for the HARDENED (`--poison-join`) term]
  STATUS-vir row 722 stage 3 (PREDICTIONS-CARES-SIZE-SRC ZR4): cares_size_fixed's S2B instance (the typed term
  compile_refines_noovf compiles) evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eZj'`,
  carried across the annotations by the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as p1's SrcTypedUp. No ⟶₂
  lemma about cares_size_fixed is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcZj
import Brownfield.S2B.TransferZj

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem zj_srcInRange_typed (name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap name)] eTyJ, σ) :=
  ST.srcInRange_transfer σ (zj_frag_eZj' name) (zj_frag_typed name) (zj_lowerT_link name).symm
    (SRCZJ.cares_size_cvj_srcInRange name Ln σ hf hLn)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.zj_srcInRange_typed
