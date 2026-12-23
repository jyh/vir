/-
  STATUS-vir row 585 stage 3 (PREDICTIONS-STRLCPY-SRC SR4): strlcpy's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eSv'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as crc32's SrcTyped. No ⟶₂ lemma about strlcpy is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcSv
import Brownfield.S2B.TransferSv

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem sv_srcInRange_typed (dsize s d : Int) (Ls : Nat) (σ : Store) (hs : σ.R.lookup s = some Ls) (hLs : Ls ≤ 2 ^ 60)
    (hds : (BitVec.ofInt 64 dsize).toNat ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap s), .const (.cap d)] (eTyS dsize), σ) :=
  ST.srcInRange_transfer σ (sv_frag_eSv' dsize s d) (sv_frag_typed dsize s d) (sv_lowerT_link dsize s d).symm
    (SRCS.strlcpy_cv_srcInRange d s dsize Ls σ hs hLs hds)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.sv_srcInRange_typed
