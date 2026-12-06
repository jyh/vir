/-
  STATUS-vir row 792 S4b LEMMA PROBE 14 (exploratory, before any pin): the spec-side tools S4's composite needs, each tried once.
  (1) lc_le: lc s ≤ |s|;  (2) encW_len: |(encW s).1| ≤ |s| + 2 (from relA1_main), the room every block asks;
  (3) bsR_len: |bsR name fn z m| = (z − m).toNat;
  (4) enc_dot: dotW's disjunction (m = 1 exactly for the name ".") makes `enc` of the whole name the writer's `encW` from m.
-/
import Brownfield.GreenCaresRelA1
import Brownfield.GreenUnescM2V2

namespace Brownfield.WJL14
open Brownfield.CS (encW enc lab)
open Brownfield.CK (lc)
open Brownfield.CRA1 (tlA cntA1L relA1_main)
open Brownfield.SU (bsR bsN byt)
open Brownfield.SL (NoZ)

theorem lc_le : ∀ (n : Nat) (s : List Nat), s.length ≤ n → lc s ≤ s.length
  | _, [], _ => by simp [lc]
  | _, [_], _ => by simp [lc]
  | 0, _ :: _ :: _, hn => by simp at hn
  | n + 1, b :: c :: r, hn => by
    simp only [List.length_cons] at hn
    by_cases h : b = 92
    · have ih := lc_le n r (by omega)
      have e : lc (b :: c :: r) = 1 + lc r := by simp [lc, h]
      rw [e]
      simp only [List.length_cons]
      omega
    · have ih := lc_le n (c :: r) (by simp only [List.length_cons]; omega)
      have e : lc (b :: c :: r) = 1 + lc (c :: r) := by simp [lc, h]
      rw [e]
      simp only [List.length_cons] at ih ⊢
      omega

theorem encW_len (s : List Nat) : (encW s).1.length ≤ s.length + 2 := by
  have h1 := relA1_main s.length s (Nat.le_refl _)
  have h2 := lc_le s.length s (Nat.le_refl _)
  have h3 : tlA s ≤ 1 := by unfold tlA; split <;> omega
  unfold cntA1L at h1
  omega

theorem bsR_len (name : Int) (fn : Int → Int) (z m : Int) : (bsR name fn z m).length = (z - m).toNat :=
  Brownfield.SM.bsN_len name fn _ m

theorem enc_dot (name : Int) (fn : Int → Int) (z m : Int) (hz : 0 ≤ z) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z)
    (hm : (m = 1 ∧ byt name fn 0 = 46 ∧ BitVec.ofInt 8 (fn (name + 1)) = 0) ∨
      (m = 0 ∧ ¬ (byt name fn 0 = 46 ∧ BitVec.ofInt 8 (fn (name + 1)) = 0))) :
    enc (bsR name fn z 0) = encW (bsR name fn z m) ∧ 0 ≤ m ∧ m ≤ z := by
  rcases hm with ⟨rfl, h46, h1⟩ | ⟨rfl, hn⟩
  · -- the name ".": its NUL is at 1
    have hz1 : z = 1 := by
      have hpos : 0 < z := by
        rcases Int.lt_or_eq_of_le hz with h | h
        · exact h
        · exfalso
          subst h
          have : byt name fn 0 = 0 := by unfold byt; rw [hz0]; rfl   -- bf-758: simp took name + 0 to name first
          omega
      by_contra hne
      exact hnz 1 (by omega) (by omega) h1
    subst hz1
    have hs : bsR name fn 1 0 = [46] := by
      simp [bsR, bsN, h46]
    have he : bsR name fn 1 1 = [] := by simp [bsR, bsN]
    refine ⟨?_, by omega, by omega⟩
    rw [hs, he]
    simp [enc]
  · refine ⟨?_, le_refl 0, hz⟩
    unfold enc
    rw [if_neg]
    intro hs
    have hl := congrArg List.length hs
    rw [bsR_len] at hl
    simp only [List.length_cons, List.length_nil] at hl
    have hz1 : z = 1 := by omega
    subst hz1
    apply hn
    refine ⟨?_, hz0⟩
    have h0 : bsR name fn 1 0 = [byt name fn 0] := by simp [bsR, bsN]
    rw [h0] at hs
    simpa using hs

end Brownfield.WJL14

#print axioms Brownfield.WJL14.lc_le
#print axioms Brownfield.WJL14.encW_len
#print axioms Brownfield.WJL14.bsR_len
#print axioms Brownfield.WJL14.enc_dot
