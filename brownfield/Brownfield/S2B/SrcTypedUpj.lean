/-
  [row 745 p1 stages 1-3, PREDICTIONS-HARDENED-UPJ-1: DERIVED from SrcTypedUp.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 705 stage 3 (PREDICTIONS-SUDO-P1-SRC PR4): p1's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eUpj'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as D6's SrcTypedUv. No ⟶₂ lemma about p1 is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcUpj
import Brownfield.S2B.TransferUpj

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem upj_srcInRange_typed (size k fr ua : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUpj size k), σ) :=
  ST.srcInRange_transfer σ (upj_frag_eUpj' size k fr ua) (upj_frag_typed size k fr ua) (upj_lowerT_link size k fr ua).symm
    (SRCPJ.unesc_p1_cvj_srcInRange ua fr size k Lf σ hf hLf)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.upj_srcInRange_typed
