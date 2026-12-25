/-
  STATUS-vir row 1012 (PREDICTIONS-STEPS-STRLCPY-Z): the start's memory facts for strlcpy's step bound in L, from
  `strlcpy_x86_reaches`'s own premises. Generic in the two regions; names no code.
  - `sep_left_cell`: in `(σ ⊎ σf)` with `(RegionAt s Ls fs ∗ RegionAt d Ld fd) σ`, the left region's cell s + L, and s ≠ d.
  - `ofInt8_ofInt64`: a word's low byte read as the tests read it (`BitVec.ofInt 8` of its toInt) is the int's low byte.
  - `sv_zero_word`: the word memory `scaleMem (σ ⊎ σf)` holds `BitVec.ofInt 64 (fs (s + L))` at the src cell L.
  - `sv_zero_disj`: no dst cell (index j, 0 ≤ j < Ld) has that cell's address.
-/
import Brownfield.S2B.LoaderB
import VIRL2.Axioms

namespace Brownfield.S2BZ
open VIRC VIRL1 VIRL2 Brownfield.LoaderB

theorem sep_left_cell {s d : Int} {Ls Ld : Nat} {fs fd : Int → Int} {σ σf : Store}
    (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ) {L : Int} (h0 : 0 ≤ L) (h1 : L < Ls) :
    (σ ⊎ σf).H.lookup (s + L) = some (fs (s + L)) ∧ s ≠ d := by
  obtain ⟨σ1, σ2, ⟨hdH, hdR⟩, rfl, h1r, h2r⟩ := hP
  have hin : Store.InRegion (s + L) s Ls := ⟨by omega, by omega⟩
  have hH1 : σ1.H.lookup (s + L) = some (fs (s + L)) := by rw [h1r.2, if_pos hin]
  have hmH : (s + L) ∈ σ1.H := Finmap.mem_iff.2 ⟨_, hH1⟩
  constructor
  · show ((σ1.H ∪ σ2.H) ∪ σf.H).lookup (s + L) = some (fs (s + L))
    rw [Finmap.lookup_union_left (Finmap.mem_union.2 (Or.inl hmH)), Finmap.lookup_union_left hmH, hH1]
  · intro hsd
    have hs1 : s ∈ σ1.R := by rw [h1r.1, Finmap.mem_singleton]
    have hs2 : s ∈ σ2.R := by rw [h2r.1, Finmap.mem_singleton]; exact hsd
    exact hdR s hs1 hs2

theorem ofInt8_ofInt64 (v : Int) : BitVec.ofInt 8 (BitVec.ofInt 64 v).toInt = BitVec.ofInt 8 v := by
  rw [BitVec.toInt_ofInt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have h256 : ((2 ^ 8 : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := ⟨2 ^ 56, by decide⟩
  rw [← Int.emod_emod_of_dvd _ h256, Int.bmod_emod, Int.emod_emod_of_dvd _ h256]

theorem sv_zero_word {s d : Int} {Ls Ld : Nat} {fs fd : Int → Int} {σ σf : Store}
    (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ) (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf))
    (hcl : CellsInR (σ ⊎ σf)) (hsR : (σ ⊎ σf).R.lookup s = some Ls) {L : Int} (h0 : 0 ≤ L) (h1 : L < Ls) :
    scaleMem (σ ⊎ σf) (cellAddr (scaleLay s) (BitVec.ofInt 64 L)) = BitVec.ofInt 64 (fs (s + L)) := by
  obtain ⟨hlook, -⟩ := sep_left_cell (σf := σf) hP h0 h1
  obtain ⟨-, hM⟩ := loader_ok hw hpl hcl
  have hL : BitVec.ofInt 64 L = BitVec.ofNat 64 L.toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  rw [hL]
  exact hM s Ls hsR L.toNat (by omega) (fs (s + L)) (by rw [Int.toNat_of_nonneg h0]; exact hlook)

theorem sv_zero_disj {s d : Int} {Ls Ld : Nat} {fs fd : Int → Int} {σ σf : Store}
    (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ) (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf))
    (hcl : CellsInR (σ ⊎ σf)) (hsR : (σ ⊎ σf).R.lookup s = some Ls) (hdR : (σ ⊎ σf).R.lookup d = some Ld)
    {L : Int} (h0 : 0 ≤ L) (h1 : L < Ls) :
    ∀ j : W, 0 ≤ j.toInt → j.toInt < (BitVec.ofNat 64 Ld).toInt →
      cellAddr (scaleLay d) j ≠ cellAddr (scaleLay s) (BitVec.ofInt 64 L) := by
  intro j hj0 hj1 heq
  obtain ⟨-, hsd⟩ := sep_left_cell (σf := σf) hP h0 h1
  obtain ⟨hlay, -⟩ := loader_ok hw hpl hcl
  have hLd : Ld < 2 ^ 63 := (hlay.fits d Ld hdR).2
  rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)] at hj1
  have hjn : j.toInt = (j.toNat : Int) := by
    have hc := BitVec.toInt_eq_toNat_cond j
    split at hc
    · exact hc
    · have := j.isLt; omega
  have hj : BitVec.ofNat 64 j.toNat = j := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hL : BitVec.ofInt 64 L = BitVec.ofNat 64 L.toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  rw [← hj, hL] at heq
  have := cellAddr_inj hlay hdR hsR (i := j.toNat) (j := L.toNat) (by omega) (by omega) heq
  exact hsd this.1.symm

end Brownfield.S2BZ

#print axioms Brownfield.S2BZ.sv_zero_word
#print axioms Brownfield.S2BZ.sv_zero_disj
#print axioms Brownfield.S2BZ.ofInt8_ofInt64
