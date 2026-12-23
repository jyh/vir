/-
  STATUS-vir row 548, D6 value stage DV1 (PREDICTIONS-SUDO-D6-VALUE-1): D6's INNER loop with user_args's contents, over the
  UNMODIFIED term TL_unesc_packed_fixed_mc. One argument runs from s to its least zero z, and R is the output after it. The
  invariant at block 3 is V1's u1V with R carried: `P ++ (unesc (bsR fr ff z o) ++ R) = S`, where S is the whole output.
  The case tree is u1V's, block for block. Its two exits are premises, discharged in DV2:
  - H11d: NULL in the loop at t = D;
  - H13: the argument's end at o = z.
  GreenUnesc1, GreenUnescV1 and GreenUnescD6 are not edited.
-/
import Brownfield.GreenUnescV1
import Brownfield.GreenUnescD6

namespace Brownfield.SD
open VIRC VIRL1 VIRL2
open Brownfield.SL (sext8_ne not_dec_true)
open Brownfield.SU (PostV unesc unesc_keep unesc_sp unesc_esc bsR bsR_succ bsR_end byt isSp isSp_t isSp_f1 isSp_f2 put
  put_snoc rd_bs rd_sp rd_ge9 rd_le13 room_ge room_lt dec_false)

/-- The value triple from block n's entry over D6's term, with user_args's contents g. -/
def TVd (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (v0 : Atom₂) (hU : Int → Int) (n : Nat) (sz kk sa ka : BitVec 64)
    (t o r : Int) (fl : Bool) (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatD (sD n sz kk sa ka t o r ua fr fl)) (PostV fr ua Lf Lu ff v0 hU)

/-- No zero byte in from[s, z): V1's NoZ counts from 0, an argument starts at s. -/
def NoZr (fr : Int) (ff : Int → Int) (s z : Int) : Prop := ∀ j, s ≤ j → j < z → BitVec.ofInt 8 (ff (fr + j)) ≠ 0

/-- H11d: block 11 (NULL in the inner loop) at t = D, with P a proper prefix of the whole output S. Discharged in DV2. -/
def H11d (fr ua : Int) (Lf Lu : Nat) (ff fu : Int → Int) (S : List Nat) (v0 : Atom₂) (hU : Int → Int)
    (sz kk sa ka : BitVec 64) (r : Int) (fl : Bool) : Prop :=
  ∀ (t o : Int) (P q : List Nat), (P.length : Int) = t → t = sa.toNat → q ≠ [] → P ++ q = S →
    TVd fr ua Lf Lu ff v0 hU 11 sz kk sa ka t o r fl (put ua P fu)

section
variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {S : List Nat} {v0 : Atom₂} {hU : Int → Int}

/-- Block 9 (if.then): `from++` past the backslash, then block 10 at o + 1 (V1's u7V). -/
theorem d9V (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) (ho : 0 ≤ o) (hoL : o < Lf)
    (H : TVd fr ua Lf Lu ff v0 hU 10 sz kk sa ka t (o + 1) r fl g) : TVd fr ua Lf Lu ff v0 hU 9 sz kk sa ka t o r fl g := by
  unfold TVd at *; refine goD 9 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD H rfl rfl

/-- Block 10, the join (V1's u8V): NULL at t = D (H11d, with the byte at o still to write), or block 12's store of byt o at t
  and back to block 3 at (t + 1, o + 1) with P extended by that byte (H3). -/
theorem d10V (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (r : Int) (fl : Bool)
    (H11 : H11d fr ua Lf Lu ff fu S v0 hU sz kk sa ka r fl) (t o : Int) (P q : List Nat) (hP : (P.length : Int) = t)
    (h0 : 0 ≤ t) (ht : t ≤ sa.toNat) (ho : 0 ≤ o) (hoL : o < Lf) (hall : P ++ (byt fr ff o :: q) = S)
    (H3 : t < sa.toNat → TVd fr ua Lf Lu ff v0 hU 3 sz kk sa ka (t + 1) (o + 1) r fl (put ua (P ++ [byt fr ff o]) fu)) :
    TVd fr ua Lf Lu ff v0 hU 10 sz kk sa ka t o r fl (put ua P fu) := by
  unfold TVd; refine goD 10 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jD (H11 t o P _ hP (room_ge h0 ht hc) (List.cons_ne_nil _ _) hall) rfl rfl
  · have htl : t < sa.toNat := room_lt h0 ht hc
    refine goD 12 rfl rfl rfl ?_; vrunV FatD_subst
    have H := H3 htl
    rw [put_snoc ua P fu (byt fr ff o) hP] at H
    exact jD H rfl rfl

/-- DW1: the inner loop at block 3 with the value invariant, by strong induction on z − o (V1's u1V with R carried). -/
theorem d3V (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (s z : Int) (hs0 : 0 ≤ s) (hzL : z < (Lf : Int))
    (hzz : BitVec.ofInt 8 (ff (fr + z)) = 0) (hnz : NoZr fr ff s z) (R : List Nat) (r : Int) (fl : Bool)
    (H11 : H11d fr ua Lf Lu ff fu S v0 hU sz kk sa ka r fl)
    (H13 : ∀ (t : Int) (P : List Nat), (P.length : Int) = t → t ≤ sa.toNat → P ++ R = S →
      TVd fr ua Lf Lu ff v0 hU 13 sz kk sa ka t z r fl (put ua P fu)) :
    ∀ (m : Nat) (t o : Int) (P : List Nat), m = (z - o).toNat → s ≤ o → o ≤ z → 0 ≤ t → (P.length : Int) = t →
      t ≤ sa.toNat → P ++ (unesc (bsR fr ff z o) ++ R) = S →
      TVd fr ua Lf Lu ff v0 hU 3 sz kk sa ka t o r fl (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P hm hso hoz ht0 hP htD hall
    have ho : 0 ≤ o := by omega
    have hoL : o < Lf := by omega
    unfold TVd; refine goD 3 rfl rfl rfl ?_; vrunV FatD_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- from[o] is not zero, so o < z
      have hb : BitVec.ofInt 8 (ff (fr + o)) ≠ 0 := not_dec_true hc
      have hlt : o < z := by
        rcases Int.lt_or_eq_of_le hoz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hzz
      have hr := bsR_succ fr ff z o hlt
      -- every arrival at block 10 that copies the byte at o
      have H10o : P ++ (byt fr ff o :: (unesc (bsR fr ff z (o + 1)) ++ R)) = S →
          TVd fr ua Lf Lu ff v0 hU 10 sz kk sa ka t o r fl (put ua P fu) := fun h =>
        d10V sz kk sa ka hsz r fl H11 t o P _ hP ht0 htD ho hoL h
          (fun htl => ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) rfl (by omega) (by omega) (by omega)
            (by simp; omega) (by omega) (by rw [List.append_assoc, List.singleton_append]; exact h))
      refine goD 4 rfl rfl rfl ?_; vrunV FatD_subst
      refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => ?_)
      · -- a backslash at o
        have h92 : byt fr ff o = 92 := by
          try simp only [Int.add_zero] at hc2
          exact of_decide_eq_true ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc2)
        refine goD 5 rfl rfl rfl ?_; vrunV FatD_subst
        refine ite_cases rfl rfl (fun hc3 => ?_) (fun hc3 => ?_)
        · -- from[o + 1] is not zero, so o + 1 < z and the rest is 92 :: c :: …
          have hb1 : BitVec.ofInt 8 (ff (fr + (o + 1))) ≠ 0 := sext8_ne (not_dec_true hc3)
          have hlt1 : o + 1 < z := by
            rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
            · exact h
            · exfalso; rw [h] at hb1; exact hb1 hzz
          have hr1 := bsR_succ fr ff z (o + 1) hlt1
          have hall' := hall
          rw [hr, h92, hr1] at hall'
          -- the escape: block 9, then block 10 copying c at o + 1
          have H9 : isSp (byt fr ff (o + 1)) = false → TVd fr ua Lf Lu ff v0 hU 9 sz kk sa ka t o r fl (put ua P fu) :=
            fun hs => d9V sz kk sa ka t o r fl _ ho hoL
              (d10V sz kk sa ka hsz r fl H11 t (o + 1) P _ hP ht0 htD (by omega) (by omega)
                (by rw [unesc_esc hs, List.cons_append] at hall'; exact hall')
                (fun htl => ih _ (by omega) (t + 1) (o + 1 + 1) (P ++ [byt fr ff (o + 1)]) rfl (by omega) (by omega)
                  (by omega) (by simp; omega) (by omega)
                  (by rw [unesc_esc hs, List.cons_append] at hall'
                      rw [List.append_assoc, List.singleton_append]; exact hall')))
          -- a space after the backslash: block 10 copying the backslash at o
          have H10s : isSp (byt fr ff (o + 1)) = true →
              TVd fr ua Lf Lu ff v0 hU 10 sz kk sa ka t o r fl (put ua P fu) := fun hs =>
            H10o (by rw [h92, hr1, ← List.cons_append, ← unesc_sp hs]; exact hall')
          refine goD 6 rfl rfl rfl ?_; vrunV FatD_subst
          refine ite_cases rfl rfl (fun hc4 => ?_) (fun hc4 => ?_)
          · have h32 : byt fr ff (o + 1) = 32 := of_decide_eq_true ((rd_sp _).symm.trans hc4)
            exact jD (H10s (by rw [h32]; rfl)) rfl rfl
          · have h32 : byt fr ff (o + 1) ≠ 32 := of_decide_eq_false ((rd_sp _).symm.trans hc4)
            refine goD 7 rfl rfl rfl ?_; vrunV FatD_subst
            refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
            · have h9 : 9 ≤ byt fr ff (o + 1) := of_decide_eq_true ((rd_ge9 _).symm.trans hc5)
              refine goD 8 rfl rfl rfl ?_; vrunV FatD_subst
              refine ite_cases rfl rfl (fun hc6 => ?_) (fun hc6 => ?_)
              · have h13 : byt fr ff (o + 1) ≤ 13 := of_decide_eq_true ((rd_le13 _).symm.trans hc6)
                exact jD (H10s (isSp_t h9 h13)) rfl rfl
              · have h13 : ¬ byt fr ff (o + 1) ≤ 13 := of_decide_eq_false ((rd_le13 _).symm.trans hc6)
                exact jD (H9 (isSp_f2 h32 (by omega))) rfl rfl
            · have h9 : ¬ 9 ≤ byt fr ff (o + 1) := of_decide_eq_false ((rd_ge9 _).symm.trans hc5)
              exact jD (H9 (isSp_f1 h32 (by omega))) rfl rfl
        · -- from[o + 1] is zero: o + 1 = z, and the backslash is the argument's last byte, kept
          have hz1 : BitVec.ofInt 8 (ff (fr + (o + 1))) = 0 := Brownfield.SL.sext8_eq (dec_false hc3)
          have hL1 : o + 1 = z := by
            rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
            · exact absurd hz1 (hnz (o + 1) (by omega) h)
            · exact h
          refine jD (H10o ?_) rfl rfl
          rw [hr, hL1, bsR_end] at hall
          rw [hL1, bsR_end]
          exact hall
      · -- not a backslash: the byte at o is kept
        have hne : byt fr ff o ≠ 92 := by
          try simp only [Int.add_zero] at hc2
          exact of_decide_eq_false ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc2)
        refine jD (H10o ?_) rfl rfl
        rw [hr, unesc_keep hne, List.cons_append] at hall
        exact hall
    · -- from[o] is zero: o = z, the argument is written, block 13
      have hz : BitVec.ofInt 8 (ff (fr + o)) = 0 := dec_false hc
      have hoe : o = z := by
        rcases Int.lt_or_eq_of_le hoz with h | h
        · exact absurd hz (hnz o hso h)
        · exact h
      subst hoe
      rw [bsR_end] at hall
      exact jD (H13 t P hP htD hall) rfl rfl

end

end Brownfield.SD

#print axioms Brownfield.SD.d10V
#print axioms Brownfield.SD.d3V
