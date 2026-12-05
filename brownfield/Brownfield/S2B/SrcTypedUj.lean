/-
  [row 745 D6 stage 3, PREDICTIONS-HARDENED-UJ-2: DERIVED from SrcTypedUv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) loop]
  STATUS-vir row 586 stage 3 (PREDICTIONS-SUDO-D6-SRC UR4): D6's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eUj'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as strlcpy's SrcTypedSv. No ⟶₂ lemma about D6 is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcUj
import Brownfield.S2B.TransferUj

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem uj_srcInRange_typed (size k fr ua : Int) (Lf : Nat) (σ : Store) (hf : σ.R.lookup fr = some Lf) (hLf : Lf ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUj size k), σ) :=
  ST.srcInRange_transfer σ (uj_frag_eUj' size k fr ua) (uj_frag_typed size k fr ua) (uj_lowerT_link size k fr ua).symm
    (SRCUJ.unesc_cvj_srcInRange ua fr size k Lf σ hf hLf)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.uj_srcInRange_typed
