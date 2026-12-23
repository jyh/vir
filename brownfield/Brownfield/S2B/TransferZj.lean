/-
  [row 734 stages 1+2, PREDICTIONS-HARDENED-ZV-1: DERIVED from TransferZv.lean by exact renames for the HARDENED (`--poison-join`) term; then by hand: `hbyte` in zj_value_typed]
  STATUS-vir row 722 stage 2 (PREDICTIONS-CARES-SIZE-STATICS ZS3): cares_size_fixed's L2 value (stage 0b,
  `ZJ.cares_size_cvj_value` over `eZj'`) carried onto the TYPED instance that S2B's chain compiles, through S1, as row 588's
  TransferAv: a ⟶₂ `ret` of the typed instance is an IR `done` of its `lowerT` (`s1_refines`), which is `eZj'`'s `lowerT`, whose
  IR `done` is a ⟶₂ `ret` of `eZj'` (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only. The proof text is TransferAv's.
-/
import Brownfield.S2B.StaticsZj
import Brownfield.GreenCaresSizeCvJ
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)

set_option maxRecDepth 200000 in
/-- ZS3: the typed instance and `eZj'` have one IR program. -/
theorem zj_lowerT_link (name : Int) :
    lowerT (instL 0 [.const (.cap name)] eTyJ) = lowerT (ZJ.eZj' name) := rfl

set_option maxRecDepth 200000 in
theorem zj_frag_typed (name : Int) :
    Fragment.ok (instL 0 [.const (.cap name)] eTyJ) = true := rfl

set_option maxRecDepth 200000 in
theorem zj_frag_eZj' (name : Int) : Fragment.ok (ZJ.eZj' name) = true := rfl

/-- ZS3: every ⟶₂ run of S2B's typed instance that returns, returns `strlen(name) + 2` as `bits 64` (z + 2, z the index of
  name's FIRST zero byte), with the region unchanged. cares_size_cvj_value's hypotheses: the zero at z inside the region, no zero
  before it (NoZ), and z < 2^63. -/
theorem zj_value_typed (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hz63 : z < 2 ^ 63)
    (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (σ σf : Store) (hP : RegionAt name Ln fn σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap name)] eTyJ, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w64 (BitVec.ofInt 64 (z + 2))) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ RegionAt name Ln fn σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (zj_frag_typed name) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [zj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (zj_frag_eZj' name) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := ZJ.cares_size_cvj_value name z Ln fn hz0 hzL hzero hnz hz63 hbyte σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.zj_lowerT_link
#print axioms Brownfield.S2BS.zj_frag_typed
#print axioms Brownfield.S2BS.zj_frag_eZj'
#print axioms Brownfield.S2BS.zj_value_typed
