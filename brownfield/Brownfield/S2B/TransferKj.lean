/-
  [row 735 stages 1+2, PREDICTIONS-HARDENED-KJ-1: DERIVED from TransferKv.lean by ordered renames for the HARDENED (`--poison-join`) count; then by hand: `hbyte` in kj_value_typed]
  STATUS-vir row 722 cares_count stage 2 (PREDICTIONS-CARES-COUNT-STATICS KS3): cares_count's L2 value (stage 0b,
  `KJ.cares_count_cvj_value` over `eKj'`) carried onto the TYPED instance that S2B's chain compiles, through S1, as this row's
  TransferZv (tools/mk_cares_count_s2.py): a ⟶₂ `ret` of the typed instance is an IR `done` of its `lowerT` (`s1_refines`), which
  is `eKj'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eKj'` (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.
-/
import Brownfield.S2B.StaticsKj
import Brownfield.GreenCaresCountCvJ
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.CK (cntK)

set_option maxRecDepth 200000 in
/-- KS3: the typed instance and `eKj'` have one IR program. -/
theorem kj_lowerT_link (name : Int) :
    lowerT (instL 0 [.const (.cap name)] eTyKj) = lowerT (KJ.eKj' name) := rfl

set_option maxRecDepth 200000 in
theorem kj_frag_typed (name : Int) :
    Fragment.ok (instL 0 [.const (.cap name)] eTyKj) = true := rfl

set_option maxRecDepth 200000 in
theorem kj_frag_eKj' (name : Int) : Fragment.ok (KJ.eKj' name) = true := rfl

/-- KS3: every ⟶₂ run of S2B's typed instance that returns, returns cntK (the VULNERABLE count of name's bytes before its
  FIRST zero at z) as `bits 32`, with the region unchanged. cares_count_cvj_value's hypotheses: the zero at z inside the region,
  no zero before it (NoZ), cntK < 2^31, and `hbyte` (every cell of the region a byte). -/
theorem kj_value_typed (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hK : cntK name fn z < 2 ^ 31)
    (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (σ σf : Store) (hP : RegionAt name Ln fn σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap name)] eTyKj, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK name fn z))) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ RegionAt name Ln fn σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (kj_frag_typed name) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [kj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (kj_frag_eKj' name) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := KJ.cares_count_cvj_value name z Ln fn hz0 hzL hzero hnz hK hbyte σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.kj_lowerT_link
#print axioms Brownfield.S2BS.kj_frag_typed
#print axioms Brownfield.S2BS.kj_frag_eKj'
#print axioms Brownfield.S2BS.kj_value_typed
