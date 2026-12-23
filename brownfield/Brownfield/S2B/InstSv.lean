/-
  STATUS-vir row 585 stage 4 (PREDICTIONS-STRLCPY-X86 SX1): strlcpy's typed instance, compiled by S1∘S2 against the scaled loader:
  every returning ⟶₂ run is matched by a word run that ends `done` with a VRel-related result, and that result is strlcpy's
  value L. crc32's InstCv, re-aimed: stage 2's `sv_compile_noovf`, its `hsrc` discharged by stage 3's `sv_srcInRange_typed`
  (src's length and dsize bounded by `Placed`), and the value rewritten by stage 2's `sv_value_typed`.
-/
import Brownfield.S2B.EnvSv
import Brownfield.S2B.SrcTypedSv
import Brownfield.S2B.TransferSv

namespace Brownfield.S2BI
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ ofInt_le)

theorem strlcpy_cv_compiled (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int)
    (hdsR : inRange dsize = true) (hds : 0 ≤ dsize ∧ dsize ≤ Ld)
    (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L)
    (σ σf : Store) (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hsR : (σ ⊎ σf).R.lookup s = some Ls) (hdR : (σ ⊎ σf).R.lookup d = some Ld) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap s), .const (.cap d)] (eTyS dsize), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ k ws m', WN (lower2T Γs (eTyS dsize) []).2 k
          (.run (lower2T Γs (eTyS dsize) []).1 [scaleLay s, BitVec.ofNat 64 Ls, scaleLay d, BitVec.ofNat 64 Ld] [],
            scaleMem (σ ⊎ σf)) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γs (eTyS dsize) []).2 scaleLay σ' svTr
          (valOf (.const (.bits .w64 (BitVec.ofInt 64 L)) : Atom₂)) ws := by
  intro a σ' w hs hwv
  have hLsB : Ls ≤ 2 ^ 60 := by have := hpl s Ls hsR; omega
  have hLdB : Ld ≤ 2 ^ 60 := by have := hpl d Ld hdR; omega
  have hdsB : (BitVec.ofInt 64 dsize).toNat ≤ 2 ^ 60 := le_trans (ofInt_le hds) hLdB
  obtain ⟨k, ws, m', hrun, hv⟩ := sv_compile_noovf dsize s d Ls Ld (σ ⊎ σf) hdsR hw hpl hcl hsR hdR
    (sv_srcInRange_typed dsize s d Ls (σ ⊎ σf) hsR hLsB hdsB) a σ' w hs hwv
  rw [(sv_value_typed d s dsize Ls Ld fs fd L hds (by omega) hL0 hLL hLz hLn σ σf hP hd hw a w σ' hs hwv).1] at hv
  exact ⟨k, ws, m', hrun, hv⟩

end Brownfield.S2BI

#check @Brownfield.S2BI.strlcpy_cv_compiled
#print axioms Brownfield.S2BI.strlcpy_cv_compiled
