/-
  [row 745 D6 stages 1+2, PREDICTIONS-HARDENED-UJ-1: DERIVED from TransferUv.lean by ordered renames for the HARDENED (`--poison-join --movechk-formed`) loop; then by hand: `hbyte` in uj_value_typed]
  STATUS-vir row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS US3): D6's L2 value (stage 0b, `UJ.unesc_packed_cvj_value` over `eUj'`)
  carried onto the TYPED instance that S2B's chain compiles, through S1, as strlcpy's TransferSv: a ⟶₂ `ret` of the typed instance
  is an IR `done` of its `lowerT` (`s1_refines`), which is `eUj'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eUj'`
  (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.
-/
import Brownfield.S2B.StaticsUj
import Brownfield.GreenUnescD6CvJV2
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SD (Seg joinS vOfP hOfP)

set_option maxRecDepth 200000 in
/-- US3: the typed instance and `eUj'` have one IR program. -/
theorem uj_lowerT_link (size k fr ua : Int) :
    lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUj size k)) = lowerT (UJ.eUj' ua size fr k) := rfl

set_option maxRecDepth 200000 in
theorem uj_frag_typed (size k fr ua : Int) :
    Fragment.ok (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUj size k)) = true := rfl

set_option maxRecDepth 200000 in
theorem uj_frag_eUj' (size k fr ua : Int) : Fragment.ok (UJ.eUj' ua size fr k) = true := rfl

/-- US3: every ⟶₂ run of S2B's typed instance that returns, returns D6's value: user_args itself (`pair (bool true) (int 0)`)
  when the joined output of the k arguments fits D (size's size_t reading), else NULL; from unchanged, and user_args holding
  `hOfP`: the joined output when it fits. -/
theorem uj_value_typed (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) (hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUj size k), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt fr Lf ff ∗ RegionAt ua Lu (hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (uj_frag_typed size k fr ua) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [uj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (uj_frag_eUj' size k fr ua) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := UJ.unesc_packed_cvj_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg hbyte σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.uj_lowerT_link
#print axioms Brownfield.S2BS.uj_frag_typed
#print axioms Brownfield.S2BS.uj_frag_eUj'
#print axioms Brownfield.S2BS.uj_value_typed
