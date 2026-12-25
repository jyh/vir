/-
  STATUS-vir row 1024 (PREDICTIONS-STEPS-CARES-Z, NZ3): the start's memory fact for c-ares's count in z, from
  `cares_count_x86j_steps`'s own premises: SvZeroStart.lean's `sv_zero_word` for ONE region. The count has no dst capability,
  so there is no disjointness part (`sv_zero_disj`). Generic in the region; names no code.
  - `one_cell`: in `(σ ⊎ σf)` with `RegionAt s Ls fs σ`, the region's cell s + L.
  - `kj_zero_word`: the word memory `scaleMem (σ ⊎ σf)` holds `BitVec.ofInt 64 (fs (s + L))` at the cell L.
-/
import Brownfield.S2B.SvZeroStart

namespace Brownfield.S2BZ
open VIRC VIRL1 VIRL2 Brownfield.LoaderB

theorem one_cell {s : Int} {Ls : Nat} {fs : Int → Int} {σ σf : Store}
    (hP : RegionAt s Ls fs σ) {L : Int} (h0 : 0 ≤ L) (h1 : L < Ls) :
    (σ ⊎ σf).H.lookup (s + L) = some (fs (s + L)) := by
  have hin : Store.InRegion (s + L) s Ls := ⟨by omega, by omega⟩
  have hH : σ.H.lookup (s + L) = some (fs (s + L)) := by rw [hP.2, if_pos hin]
  have hmH : (s + L) ∈ σ.H := Finmap.mem_iff.2 ⟨_, hH⟩
  show (σ.H ∪ σf.H).lookup (s + L) = some (fs (s + L))
  rw [Finmap.lookup_union_left hmH, hH]

theorem kj_zero_word {s : Int} {Ls : Nat} {fs : Int → Int} {σ σf : Store}
    (hP : RegionAt s Ls fs σ) (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf))
    (hcl : CellsInR (σ ⊎ σf)) (hsR : (σ ⊎ σf).R.lookup s = some Ls) {L : Int} (h0 : 0 ≤ L) (h1 : L < Ls) :
    scaleMem (σ ⊎ σf) (cellAddr (scaleLay s) (BitVec.ofInt 64 L)) = BitVec.ofInt 64 (fs (s + L)) := by
  have hlook := one_cell (σf := σf) hP h0 h1
  obtain ⟨-, hM⟩ := loader_ok hw hpl hcl
  have hL : BitVec.ofInt 64 L = BitVec.ofNat 64 L.toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  rw [hL]
  exact hM s Ls hsR L.toNat (by omega) (fs (s + L)) (by rw [Int.toNat_of_nonneg h0]; exact hlook)

end Brownfield.S2BZ

#print axioms Brownfield.S2BZ.one_cell
#print axioms Brownfield.S2BZ.kj_zero_word
