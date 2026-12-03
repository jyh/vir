/-
  STATUS-vir row 607 (PREDICTIONS-M2-VALUE-2 MW2): m2's L2 value (`MV.unesc_m2_cv_value` over `eMv'`, the port) carried onto the
  TYPED instance that S2B's chain compiles, through S1, as D6's uv_value_typed: a ⟶₂ `ret` of the typed instance is an IR `done`
  of its `lowerT` (`s1_refines`), which is `eMv'`'s `lowerT` (MS3's `mv_lowerT_link`), whose IR `done` is a ⟶₂ `ret` of `eMv'`
  (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only. TransferMv is not edited.
-/
import Brownfield.S2B.TransferMv
import Brownfield.GreenUnescM2CvV2
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (allU put vT)

/-- MW2: every ⟶₂ run of S2B's typed m2 instance that returns, returns user_args itself (`pair (bool true) (int 0)`), on (V-b)'s
  hypotheses (from's least zero L, and U + 1 ≤ Lu); from unchanged, user_args holding the unescape, then a NUL, then fu. -/
theorem mv_value_typed (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int) (L : Int) (hL0 : 0 ≤ L)
    (hLL : L < (Lf : Int)) (hLz : BitVec.ofInt 8 (ff (fr + L)) = 0) (hLn : NoZ fr ff L)
    (hU : ((allU fr ff L).length : Int) + 1 ≤ Lu)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyM size), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf vT ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua (allU fr ff L ++ [0]) fu)) σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (mv_frag_typed size fr ua) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [mv_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (mv_frag_eMv' size fr ua) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := MV.unesc_m2_cv_value ua fr size Lu Lf fu ff L hL0 hLL hLz hLn hU σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩

end Brownfield.S2BS

#print axioms Brownfield.S2BS.mv_value_typed
