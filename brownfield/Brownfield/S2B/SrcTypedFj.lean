/-
  [row 738 fixed-writer stage 3, PREDICTIONS-HARDENED-FJ-5: DERIVED from SrcTypedFv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) writer]
  STATUS-vir row 722 cares_encode_fixed stage 3 (PREDICTIONS-CARES-ENCODE-FIXED-SRC FR4): the writer's S2B instance (the typed
  term compile_refines_noovf compiles) evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eFj'`,
  carried across the annotations by the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as cares_count's
  SrcTypedKv. No ⟶₂ lemma about the writer is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcFj
import Brownfield.S2B.TransferFj

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem fj_srcInRange_typed (name q0 : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln)
    (hLn : Ln ≤ 2 ^ 60) : SrcInRange (instL 0 [.const (.cap name), .const (.cap q0)] eTyFj, σ) :=
  ST.srcInRange_transfer σ (fj_frag_eFj' name q0) (fj_frag_typed name q0) (fj_lowerT_link name q0).symm
    (SRCFJ.cares_fixed_cvj_srcInRange q0 name Ln σ hf hLn)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.fj_srcInRange_typed
