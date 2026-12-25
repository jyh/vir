/-
  STATUS-vir row 585 stage 2 (PREDICTIONS-STRLCPY-STATICS SS3): strlcpy's L2 value (stage 0b, `SV.strlcpy_cv_value` over `eSv'`)
  carried onto the TYPED instance that S2B's chain compiles, through S1, as crc32's TransferCv: a ⟶₂ `ret` of the typed instance is
  an IR `done` of its `lowerT` (`s1_refines`), which is `eSv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eSv'`
  (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.
-/
import Brownfield.S2B.StaticsSv
import Brownfield.GreenStrlcpyCvV2
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ cpy)

set_option maxRecDepth 200000 in
/-- SS3: the typed instance and `eSv'` have one IR program. -/
theorem sv_lowerT_link (dsize s d : Int) :
    lowerT (instL 0 [.const (.cap s), .const (.cap d)] (eTyS dsize)) = lowerT (SV.eSv' d s dsize) := rfl

set_option maxRecDepth 200000 in
theorem sv_frag_typed (dsize s d : Int) :
    Fragment.ok (instL 0 [.const (.cap s), .const (.cap d)] (eTyS dsize)) = true := rfl

set_option maxRecDepth 200000 in
theorem sv_frag_eSv' (dsize s d : Int) : Fragment.ok (SV.eSv' d s dsize) = true := rfl

/-- SS3: every ⟶₂ run of S2B's typed instance that returns, returns strlcpy's value L (src's string length), with src unchanged
  and dst holding `cpy`: min(D − 1, L) bytes of src and a NUL after them when D ≠ 0 (D = dsize as size_t), fd elsewhere. -/
theorem sv_value_typed (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int) (hds : 0 ≤ dsize ∧ dsize ≤ Ld)
    (hLs : Ls < 2 ^ 63) (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L)
    (σ σf : Store) (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap s), .const (.cap d)] (eTyS dsize), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w64 (BitVec.ofInt 64 L)) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt s Ls fs ∗ RegionAt d Ld (cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (sv_frag_typed dsize s d) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [sv_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (sv_frag_eSv' dsize s d) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := SV.strlcpy_cv_value d s dsize Ls Ld fs fd L hds hLs hL0 hLL hLz hLn σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.sv_lowerT_link
#print axioms Brownfield.S2BS.sv_frag_typed
#print axioms Brownfield.S2BS.sv_frag_eSv'
#print axioms Brownfield.S2BS.sv_value_typed
