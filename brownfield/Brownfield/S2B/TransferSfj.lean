/-
  [row 743 stages 1+2, PREDICTIONS-HARDENED-SJ-1: DERIVED from TransferSf.lean by ordered renames for the HARDENED (`--movechk --poison-join --movechk-formed`) sum_copy; no proof edit; row 813: the frame's base is the filled `SFJ.neg16 pb g`]
  STATUS-vir row 594 stage 2 (PREDICTIONS-SUMCOPY-STATICS SF3): sum_copy's L2 value over its frame (stage 0b, `SFJ.greenF` over
  `eSf'`) carried onto the TYPED instance that S2B's chain compiles, through S1, as strlcpy's TransferSv: a ⟶₂ `ret` of the typed
  instance is an IR `done` of its `lowerT` (`s1_refines`), which is `eSf'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eSf'`
  (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.
-/
import Brownfield.S2B.StaticsSfj
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- SF3: the typed instance and `eSf'` have one IR program. -/
theorem sfj_lowerT_link (n pb p : Int) :
    lowerT (instL 0 [.const (.cap pb), .const (.cap p)] (eTySfj n)) = lowerT (SFJ.eSf' pb p n) := rfl

set_option maxRecDepth 200000 in
theorem sfj_frag_typed (n pb p : Int) :
    Fragment.ok (instL 0 [.const (.cap pb), .const (.cap p)] (eTySfj n)) = true := rfl

set_option maxRecDepth 200000 in
theorem sfj_frag_eSf' (n pb p : Int) : Fragment.ok (SFJ.eSf' pb p n) = true := rfl

/-- SF3: every ⟶₂ run of S2B's typed instance that returns, returns the sum of src's first min(n, 16) cells as a `bits 32`, with
  src unchanged, for every frame contents g it started with. Since row 813 the frame's contents are EXPLICIT: greenFc's post,
  the first min(n, 16) cells copied from src (`cpyF`). -/
theorem sfj_value_typed (pb p n : Int) (L : Nat) (f g : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hP : (RegionAt p L f ∗ RegionAt pb 16 g) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap pb), .const (.cap p)] (eTySfj n), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (b32 (sumTo f p (min n 16))) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ (RegionAt p L f ∗ RegionAt pb 16 (SFJ.cpyF f p pb (min n 16) (SFJ.neg16 pb g))) σq := by
  obtain ⟨k, hI⟩ := (s1_refines _ (sfj_frag_typed n pb p) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [sfj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (sfj_frag_eSf' n pb p) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := SFJ.greenFc p pb n L f g hn1 hn2 hL hf σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.sfj_lowerT_link
#print axioms Brownfield.S2BS.sfj_frag_typed
#print axioms Brownfield.S2BS.sfj_frag_eSf'
#print axioms Brownfield.S2BS.sfj_value_typed
