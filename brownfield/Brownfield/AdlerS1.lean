/-
  STATUS-vir row 533 (PREDICTIONS-ADLER-S1): `adler_safe` carried to S1 by NoStick.lean's generic `s1_nostick`, as `green_nostick`
  did for sum_copy. Its red is `adw` (RefuteAdler.lean): the same S1 run, one cell short, sticks.
-/
import Brownfield.NoStick
import Brownfield.RefuteAdler

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- In any disjoint frame, the S1 run of T's OWN term for zlib's adler32_z, from a region of at least len cells at buf, never
  reaches a stuck state other than `done`. -/
theorem adler_nostick (adler b len : Int) (L : Nat) (f : Int → Int) (hlen : 0 ≤ len ∧ len < 2 ^ 64) (hL : len ≤ L)
    (σ σf : Store) (hσ : RegionAt b L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    ∀ k t, IRN k (.run (tl_adler adler b len) [] [], σ ⊎ σf) t → stepIR t = none → ∃ v σ', t = (.done v, σ') := by
  obtain ⟨hsafe, hpost⟩ := adler_safe adler b len L f hlen hL σ σf hσ hd hwf
  have h := s1_nostick (eAdler adler b len) (frag_adler adler b len) (σ ⊎ σf) hsafe
    (fun a σ' hs => let ⟨v, _, hv, _⟩ := hpost a σ' hs; ⟨v, hv⟩)
  rw [lift_adler] at h
  exact h

end Brownfield

#print axioms Brownfield.adler_nostick
