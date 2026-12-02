/-
  STATUS-vir row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS US3): D6's L2 value (stage 0b, `UV.unesc_packed_cv_value` over `eUv'`)
  carried onto the TYPED instance that S2B's chain compiles, through S1, as strlcpy's TransferSv: a ⟶₂ `ret` of the typed instance
  is an IR `done` of its `lowerT` (`s1_refines`), which is `eUv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eUv'`
  (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.
-/
import Brownfield.S2B.StaticsUv
import Brownfield.GreenUnescD6CvV2
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SD (Seg joinS vOfP hOfP)

set_option maxRecDepth 200000 in
/-- US3: the typed instance and `eUv'` have one IR program. -/
theorem uv_lowerT_link (size k fr ua : Int) :
    lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k)) = lowerT (UV.eUv' ua size fr k) := rfl

set_option maxRecDepth 200000 in
theorem uv_frag_typed (size k fr ua : Int) :
    Fragment.ok (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k)) = true := rfl

set_option maxRecDepth 200000 in
theorem uv_frag_eUv' (size k fr ua : Int) : Fragment.ok (UV.eUv' ua size fr k) = true := rfl

/-- US3: every ⟶₂ run of S2B's typed instance that returns, returns D6's value: user_args itself (`pair (bool true) (int 0)`)
  when the joined output of the k arguments fits D (size's size_t reading), else NULL; from unchanged, and user_args holding
  `hOfP`: the joined output when it fits. -/
theorem uv_value_typed (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt fr Lf ff ∗ RegionAt ua Lu (hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (uv_frag_typed size k fr ua) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [uv_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (uv_frag_eUv' size k fr ua) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := UV.unesc_packed_cv_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.uv_lowerT_link
#print axioms Brownfield.S2BS.uv_frag_typed
#print axioms Brownfield.S2BS.uv_frag_eUv'
#print axioms Brownfield.S2BS.uv_value_typed
