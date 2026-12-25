/-
  [row 735 stage 3, PREDICTIONS-HARDENED-KJ-2: DERIVED from SrcTypedKv.lean by ordered renames for the HARDENED (`--poison-join`) count]
  STATUS-vir row 722 cares_count stage 3 (PREDICTIONS-CARES-COUNT-SRC KR4): cares_count's S2B instance (the typed term
  compile_refines_noovf compiles) evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eKj'`,
  carried across the annotations by the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as the size function's
  SrcTypedZv. No ⟶₂ lemma about cares_count is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcKj
import Brownfield.S2B.TransferKj

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem kj_srcInRange_typed (name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap name)] eTyKj, σ) :=
  ST.srcInRange_transfer σ (kj_frag_eKj' name) (kj_frag_typed name) (kj_lowerT_link name).symm
    (SRCKJ.cares_count_cvj_srcInRange name Ln σ hf hLn)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.kj_srcInRange_typed
