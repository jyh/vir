/-
  STATUS-vir row 705 stage 2 (PREDICTIONS-SUDO-P1-STATICS PS3): p1's L2 value off the bug (stage 0b, `UP.unesc_packed_p1_cv_value`
  over `eUp'`) carried onto the TYPED instance that S2B's chain compiles, through S1, as D6's TransferUv (its proof text; the
  statement is p1's, by tools/mk_unesc_p1_s2.py): a ⟶₂ `ret` of the typed instance is an IR `done` of its `lowerT`
  (`s1_refines`), which is `eUp'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eUp'` (`s1_converse`). No ⟶₂ lemma is new.
  Partial correctness only.
-/
import Brownfield.S2B.StaticsUp
import Brownfield.GreenUnescD6P1CvV
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SD (Seg joinS)
open Brownfield.SU (put vT)
open Brownfield.SP1 (NoBug)

set_option maxRecDepth 200000 in
/-- PS3: the typed instance and `eUv'` have one IR program. -/
theorem up_lowerT_link (size k fr ua : Int) :
    lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUp size k)) = lowerT (UP.eUp' ua size fr k) := rfl

set_option maxRecDepth 200000 in
theorem up_frag_typed (size k fr ua : Int) :
    Fragment.ok (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUp size k)) = true := rfl

set_option maxRecDepth 200000 in
theorem up_frag_eUp' (size k fr ua : Int) : Fragment.ok (UP.eUp' ua size fr k) = true := rfl

/-- PS3: every ⟶₂ run of S2B's typed instance that returns, returns p1's value on the domain (no argument hits the bug, and the
  joined output fits D, size's size_t reading): user_args itself (`pair (bool true) (int 0)`); from unchanged, and user_args
  holding the joined output with its last byte overwritten by NUL. -/
theorem up_value_typed (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)
    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUp size k), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf vT ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (up_frag_typed size k fr ua) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [up_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (up_frag_eUp' size k fr ua) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := UP.unesc_packed_p1_cv_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg hnb hSD σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.up_lowerT_link
#print axioms Brownfield.S2BS.up_frag_typed
#print axioms Brownfield.S2BS.up_frag_eUp'
#print axioms Brownfield.S2BS.up_value_typed
