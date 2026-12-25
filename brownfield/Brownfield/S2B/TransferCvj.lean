/-
  [row 750 crc32 stages 1-3, PREDICTIONS-HARDENED-CJ-1: DERIVED from TransferCv.lean by token renames (tools/mk_crc32_cvj_s123.py) for the HARDENED (`--cap-var --poison-join`) term; then by hand: `hbyte` in the value theorem, passed to crc32_cvj_value]
  STATUS-vir row 572 (PREDICTIONS-S2B-TRANSFER): crc32_z's L2 value (row 567, `CVVJ.crc32_cvj_value` over `eCvj'`) carried onto the
  TYPED instance that S2B's chain compiles, through S1: a ⟶₂ `ret` of the typed instance is an IR `done` of its `lowerT`
  (`s1_refines`), which is `eCvj'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eCvj'` (`s1_converse`). No ⟶₂ lemma is new.
  Partial correctness only.
-/
import Brownfield.S2B.StaticsCvj
import Brownfield.GreenCrc32CvJV
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BT
open VIRC VIRL1 VIRL2
open Brownfield.CRS (crc32Val)

set_option maxRecDepth 200000 in
/-- TR1: the typed instance and `eCvj'` have one IR program. -/
theorem cvj_lowerT_link (crc len g b : Int) :
    lowerT (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len)) = lowerT (CVSJ.eCvj' crc b len g) := rfl

set_option maxRecDepth 200000 in
theorem cvj_frag_typed (crc len g b : Int) :
    Fragment.ok (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len)) = true := rfl

set_option maxRecDepth 200000 in
theorem cvj_frag_eCvj' (crc len g b : Int) : Fragment.ok (CVSJ.eCvj' crc b len g) = true := rfl

/-- TR2: every ⟶₂ run of S2B's typed instance that returns, returns crc32_z's value, with both regions intact. -/
theorem cvj_value_typed (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int)
    (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cvj_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ (RegionAt b Lb fb ∗ RegionAt g 256 fg) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (cvj_frag_typed crc len g b) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [cvj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (cvj_frag_eCvj' crc len g b) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := CVVJ.crc32_cvj_value crc len b g Lb fb fg hbyte hlen hinit σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BT

#print axioms Brownfield.S2BT.cvj_lowerT_link
#print axioms Brownfield.S2BT.cvj_frag_typed
#print axioms Brownfield.S2BT.cvj_frag_eCvj'
#print axioms Brownfield.S2BT.cvj_value_typed
