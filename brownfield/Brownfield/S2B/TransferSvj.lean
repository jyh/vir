/-
  [row 746 strlcpy stages 1-3, PREDICTIONS-HARDENED-LJ-1: DERIVED from TransferSv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) term; then by hand: `hbyte` in the value theorem, passed to strlcpy_cvj_value]
  STATUS-vir row 585 stage 2 (PREDICTIONS-STRLCPY-STATICS SS3): strlcpy's L2 value (stage 0b, `SVJ.strlcpy_cvj_value` over `eSvj'`)
  carried onto the TYPED instance that S2B's chain compiles, through S1, as crc32's TransferCv: a ⟶₂ `ret` of the typed instance is
  an IR `done` of its `lowerT` (`s1_refines`), which is `eSvj'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eSvj'`
  (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.
-/
import Brownfield.S2B.StaticsSvj
import Brownfield.GreenStrlcpyCvJV2
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ cpy)

set_option maxRecDepth 200000 in
/-- SS3: the typed instance and `eSvj'` have one IR program. -/
theorem svj_lowerT_link (dsize s d : Int) :
    lowerT (instL 0 [.const (.cap s), .const (.cap d)] (eTySj dsize)) = lowerT (SVJ.eSvj' d s dsize) := rfl

set_option maxRecDepth 200000 in
theorem svj_frag_typed (dsize s d : Int) :
    Fragment.ok (instL 0 [.const (.cap s), .const (.cap d)] (eTySj dsize)) = true := rfl

set_option maxRecDepth 200000 in
theorem svj_frag_eSvj' (dsize s d : Int) : Fragment.ok (SVJ.eSvj' d s dsize) = true := rfl

/-- SS3: every ⟶₂ run of S2B's typed instance that returns, returns strlcpy's value L (src's string length), with src unchanged
  and dst holding `cpy`: min(D − 1, L) bytes of src and a NUL after them when D ≠ 0 (D = dsize as size_t), fd elsewhere. -/
theorem svj_value_typed (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int) (hds : 0 ≤ dsize ∧ dsize ≤ Ld)
    (hLs : Ls < 2 ^ 63) (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L) (hbyte : ∀ j, 0 ≤ j → j < (Ls : Int) → 0 ≤ fs (s + j) ∧ fs (s + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap s), .const (.cap d)] (eTySj dsize), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w64 (BitVec.ofInt 64 L)) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt s Ls fs ∗ RegionAt d Ld (cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (svj_frag_typed dsize s d) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [svj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (svj_frag_eSvj' dsize s d) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := SVJ.strlcpy_cvj_value d s dsize Ls Ld fs fd L hds hLs hL0 hLL hLz hLn hbyte σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.svj_lowerT_link
#print axioms Brownfield.S2BS.svj_frag_typed
#print axioms Brownfield.S2BS.svj_frag_eSvj'
#print axioms Brownfield.S2BS.svj_value_typed
