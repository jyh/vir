/-
  [row 748 adler stages 1-3, PREDICTIONS-HARDENED-AJ-1: DERIVED from TransferAv.lean by token renames for the HARDENED (`--cap-var --poison-join`) term; then by hand: `hbyte` in the value theorem, passed to adler_cvj_value]
  STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS AS3): adler32_z's L2 value (stage 0b, `AVJ.adler_cvj_value` over `eAvj'`)
  carried onto the TYPED instance that S2B's chain compiles, through S1, as row 586's TransferUv (tools/mk_s2_av.py): a ⟶₂ `ret` of the
  typed instance is an IR `done` of its `lowerT` (`s1_refines`), which is `eAvj'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of
  `eAvj'` (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.
-/
import Brownfield.S2B.StaticsAvj
import Brownfield.GreenAdlerCvJV4
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

set_option maxRecDepth 200000 in
/-- AS3: the typed instance and `eAvj'` have one IR program. -/
theorem avj_lowerT_link (adler len b : Int) :
    lowerT (instL 0 [.const (.cap b)] (eTyAj adler len)) = lowerT (AVJ.eAvj' adler b len) := rfl

set_option maxRecDepth 200000 in
theorem avj_frag_typed (adler len b : Int) :
    Fragment.ok (instL 0 [.const (.cap b)] (eTyAj adler len)) = true := rfl

set_option maxRecDepth 200000 in
theorem avj_frag_eAvj' (adler len b : Int) : Fragment.ok (AVJ.eAvj' adler b len) = true := rfl

/-- AS3: every ⟶₂ run of S2B's typed instance that returns, returns zlib's Adler-32 of the len cells at buf continued from
  adler (AdlerSpec's `adlerVal`, as `bits 64`), with the region unchanged. adler_cvj_value's hypotheses: len < 2^64 cells, all in
  the region, and on the len = 1 path adler's high half below BASE. -/
theorem avj_value_typed (adler b : Int) (L : Nat) (f : Int → Int)
    (hbyte : ∀ i : Int, 0 ≤ i → i < (L : Int) → 0 ≤ f (b + i) ∧ f (b + i) ≤ 255)
    (len : Nat) (hlen : len < 2 ^ 64) (hL : len ≤ L)
    (hb0 : len = 1 → (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521)
    (σ σf : Store) (hP : RegionAt b L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap b)] (eTyAj adler len), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w64 (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len))) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ RegionAt b L f σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (avj_frag_typed adler len b) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [avj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (avj_frag_eAvj' adler len b) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := AVJ.adler_cvj_value adler b L f hbyte len hlen hL hb0 σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.avj_lowerT_link
#print axioms Brownfield.S2BS.avj_frag_typed
#print axioms Brownfield.S2BS.avj_frag_eAvj'
#print axioms Brownfield.S2BS.avj_value_typed
