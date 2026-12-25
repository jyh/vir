/-
  [row 746 strlcpy stages 1-3, PREDICTIONS-HARDENED-LJ-1: DERIVED from SrcTypedSv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) term]
  STATUS-vir row 585 stage 3 (PREDICTIONS-STRLCPY-SRC SR4): strlcpy's S2B instance (the typed term compile_refines_noovf compiles)
  evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eSvj'`, carried across the annotations by
  the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as crc32's SrcTyped. No ⟶₂ lemma about strlcpy is added.
-/
import Brownfield.S2B.SrcTransfer
import Brownfield.S2B.SrcSvj
import Brownfield.S2B.TransferSvj

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

theorem svj_srcInRange_typed (dsize s d : Int) (Ls : Nat) (σ : Store) (hs : σ.R.lookup s = some Ls) (hLs : Ls ≤ 2 ^ 60)
    (hds : (BitVec.ofInt 64 dsize).toNat ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap s), .const (.cap d)] (eTySj dsize), σ) :=
  ST.srcInRange_transfer σ (svj_frag_eSvj' dsize s d) (svj_frag_typed dsize s d) (svj_lowerT_link dsize s d).symm
    (SRCSJ.strlcpy_cvj_srcInRange d s dsize Ls σ hs hLs hds)

end Brownfield.S2BS

#print axioms Brownfield.S2BS.svj_srcInRange_typed
