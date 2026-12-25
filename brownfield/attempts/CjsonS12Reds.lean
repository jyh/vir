/-
  row 1053, the reds of cJSON_Minify's transfer theorem (PREDICTIONS-CJSON-X86-S12-REDS): S2B/TransferCj's `cj_value_typed` three more
  times, each in its own namespace, with the proof text of the theorem itself.
    A  the post says that the buffer is left as it was (`s ++ [0]` in place of `region s out`): RED
    B  the post says that the run returns 1: RED
    C  the theorem's own statement again: GREEN (the control: the text that A and B change is what makes them red)
  The statements differ from the theorem's in the one place named. This file is not a module of the library; it is built alone.
-/
import Brownfield.S2B.TransferCj

namespace Brownfield.R1053S12.A
open VIRC VIRL1 VIRL2 Brownfield.S2BS

theorem value_A (json : Int) (s out : List Nat) (hT : CJV.Text s) (hm : CJM.minify s = some out)
    (σ σf : Store) (hP : RegionAt json (s.length + 1) (CJV.bufAt json (s ++ [0])) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap json)] eTyCj, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ RegionAt json (s.length + 1) (CJV.bufAt json (s ++ [0])) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (cj_frag_typed json) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [cj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (cj_frag_eCl json) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := CJV.cj_claim json s out hT hm σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.R1053S12.A

namespace Brownfield.R1053S12.B
open VIRC VIRL1 VIRL2 Brownfield.S2BS

theorem value_B (json : Int) (s out : List Nat) (hT : CJV.Text s) (hm : CJM.minify s = some out)
    (σ σf : Store) (hP : RegionAt json (s.length + 1) (CJV.bufAt json (s ++ [0])) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap json)] eTyCj, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w32 (BitVec.ofNat Width.w32.n 1)) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ RegionAt json (s.length + 1) (CJV.bufAt json (CJM.region s out)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (cj_frag_typed json) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [cj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (cj_frag_eCl json) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := CJV.cj_claim json s out hT hm σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.R1053S12.B

namespace Brownfield.R1053S12.C
open VIRC VIRL1 VIRL2 Brownfield.S2BS

theorem value_C (json : Int) (s out : List Nat) (hT : CJV.Text s) (hm : CJM.minify s = some out)
    (σ σf : Store) (hP : RegionAt json (s.length + 1) (CJV.bufAt json (s ++ [0])) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap json)] eTyCj, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ RegionAt json (s.length + 1) (CJV.bufAt json (CJM.region s out)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (cj_frag_typed json) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [cj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (cj_frag_eCl json) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := CJV.cj_claim json s out hT hm σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.R1053S12.C

#print axioms Brownfield.R1053S12.A.value_A
#print axioms Brownfield.R1053S12.B.value_B
#print axioms Brownfield.R1053S12.C.value_C
