/-
  [row 745 p1 stages 1-3, PREDICTIONS-HARDENED-UPJ-1: DERIVED from TransferUp.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop; then by hand: `hbyte` in upj_value_typed]
  STATUS-vir row 705 stage 2 (PREDICTIONS-SUDO-P1-STATICS PS3): p1's L2 value off the bug (stage 0b, `UPJ.unesc_packed_p1_cvj_value`
  over `eUpj'`) carried onto the TYPED instance that S2B's chain compiles, through S1, as D6's TransferUv (its proof text; the
  statement is p1's, by tools/mk_unesc_p1_s2.py): a ⟶₂ `ret` of the typed instance is an IR `done` of its `lowerT`
  (`s1_refines`), which is `eUpj'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eUpj'` (`s1_converse`). No ⟶₂ lemma is new.
  Partial correctness only.
-/
import Brownfield.S2B.StaticsUpj
import Brownfield.GreenUnescD6P1CvJV
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SD (Seg joinS)
open Brownfield.SU (put vT)
open Brownfield.SP1 (NoBug)

set_option maxRecDepth 200000 in
/-- PS3: the typed instance and `eUv'` have one IR program. -/
theorem upj_lowerT_link (size k fr ua : Int) :
    lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUpj size k)) = lowerT (UPJ.eUpj' ua size fr k) := rfl

set_option maxRecDepth 200000 in
theorem upj_frag_typed (size k fr ua : Int) :
    Fragment.ok (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUpj size k)) = true := rfl

set_option maxRecDepth 200000 in
theorem upj_frag_eUpj' (size k fr ua : Int) : Fragment.ok (UPJ.eUpj' ua size fr k) = true := rfl

/-- PS3: every ⟶₂ run of S2B's typed instance that returns, returns p1's value on the domain (no argument hits the bug, and the
  joined output fits D, size's size_t reading): user_args itself (`pair (bool true) (int 0)`); from unchanged, and user_args
  holding the joined output with its last byte overwritten by NUL. -/
theorem upj_value_typed (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)
    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) (hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUpj size k), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf vT ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (upj_frag_typed size k fr ua) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [upj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (upj_frag_eUpj' size k fr ua) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := UPJ.unesc_packed_p1_cvj_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg hnb hSD hbyte σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.upj_lowerT_link
#print axioms Brownfield.S2BS.upj_frag_typed
#print axioms Brownfield.S2BS.upj_frag_eUpj'
#print axioms Brownfield.S2BS.upj_value_typed
