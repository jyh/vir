/-
  STATUS-vir row 607 stage M2V1 (PREDICTIONS-M2-VALUE-1): m2, sudo's fixed unescape loop with its two room checks deleted, over
  row 543's UNMODIFIED term (TL_unesc_m2_mc), WITH user_args's contents. The invariant at block 1 is GreenUnescV1's with the room
  bound deleted: `g = put ua P fu`, `P.length = t` and `P ++ unesc (bsR … o) = allU …`. No room check bounds t. The bound every
  store needs, t < Lu at block 8, comes from the invariant by length (t + 1 ≤ U, the byte at o still pending) and U ≤ Lu. Block 9
  (the default, while.end) is the ONE premise, discharged in M2V2. GreenUnesc2 and GreenUnescV1 are not edited.
-/
import Brownfield.GreenUnesc2
import Brownfield.GreenUnescV1

namespace Brownfield.SM
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ sext8_ne not_dec_true)
open Brownfield.SU (byt isSp unesc unesc_keep unesc_sp unesc_esc bsR bsR_succ bsR_end allU put put_snoc rd_bs rd_sp rd_ge9
  rd_le13 isSp_t isSp_f1 isSp_f2 dec_false PostV)

/-- The value triple from block k (m2's state: no r, no flag), with user_args's contents g. -/
def TVm (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (v0 : Atom₂) (hU : Int → Int) (k : Nat) (sz sa : BitVec 64)
    (t o : Int) (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatM (sM k sz sa t o ua fr)) (PostV fr ua Lf Lu ff v0 hU)

/-- H9mV: block 9 (the default, while.end) at from's zero, with the whole output written. Discharged in M2V2. -/
def H9mV (fr ua : Int) (Lf Lu : Nat) (ff fu : Int → Int) (L : Int) (v0 : Atom₂) (hU : Int → Int) (sz sa : BitVec 64) :
    Prop :=
  ∀ t : Int, ((allU fr ff L).length : Int) = t → TVm fr ua Lf Lu ff v0 hU 9 sz sa t L (put ua (allU fr ff L) fu)

section
variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {L : Int} {v0 : Atom₂} {hU : Int → Int}

/-- Block 7 (if.then): `from++` past the backslash, then block 8 at o + 1 (safety's w7, for the value post). -/
theorem w7V (sz sa : BitVec 64) (t o : Int) (g : Int → Int) (ho : 0 ≤ o) (hoL : o < Lf)
    (H : TVm fr ua Lf Lu ff v0 hU 8 sz sa t (o + 1) g) : TVm fr ua Lf Lu ff v0 hU 7 sz sa t o g := by
  unfold TVm at *; refine goM 7 rfl rfl rfl ?_; vrunV FatM_subst
  exact jM H rfl rfl

/-- Block 8 (if.end): the copy `*to++ = *from++` stores byt o at t, then block 1 at (t + 1, o + 1) with P extended by that
  byte (H1). t < Lu is the caller's: by length from the invariant, with no room check. -/
theorem w8V (sz sa : BitVec 64) (t o : Int) (P : List Nat) (hP : (P.length : Int) = t) (h0 : 0 ≤ t) (ht : t < Lu)
    (ho : 0 ≤ o) (hoL : o < Lf)
    (H1 : TVm fr ua Lf Lu ff v0 hU 1 sz sa (t + 1) (o + 1) (put ua (P ++ [byt fr ff o]) fu)) :
    TVm fr ua Lf Lu ff v0 hU 8 sz sa t o (put ua P fu) := by
  unfold TVm; refine goM 8 rfl rfl rfl ?_; vrunV FatM_subst
  rw [put_snoc ua P fu (byt fr ff o) hP] at H1
  exact jM H1 rfl rfl

/-- MV1: the loop at block 1 with the value invariant, by strong induction on L − o (safety's w1 and V1's u1V, with no room
  bound: t < Lu at each store comes from the invariant by length and U ≤ Lu). -/
theorem w1V (sz sa : BitVec 64) (hUL : ((allU fr ff L).length : Int) ≤ Lu) (hL0 : 0 ≤ L) (hLL : L < (Lf : Int))
    (hLz : BitVec.ofInt 8 (ff (fr + L)) = 0) (hLn : NoZ fr ff L) (H9 : H9mV fr ua Lf Lu ff fu L v0 hU sz sa) :
    ∀ (m : Nat) (t o : Int) (P : List Nat), m = (L - o).toNat → 0 ≤ o → o ≤ L → (P.length : Int) = t →
      P ++ unesc (bsR fr ff L o) = allU fr ff L →
      TVm fr ua Lf Lu ff v0 hU 1 sz sa t o (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P hm ho hoL' hP hall
    have hoL : o < Lf := by omega
    have ht0 : 0 ≤ t := by omega
    unfold TVm; refine goM 1 rfl rfl rfl ?_; vrunV FatM_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- from[o] is not zero, so o < L
      have hb : BitVec.ofInt 8 (ff (fr + o)) ≠ 0 := not_dec_true hc
      have hlt : o < L := by
        rcases Int.lt_or_eq_of_le hoL' with h | h
        · exact h
        · exfalso; subst h; exact hb hLz
      have hr := bsR_succ fr ff L o hlt
      -- every arrival at block 8 that copies the byte at o; t < Lu by length, the byte at o still pending
      have H8o : P ++ byt fr ff o :: unesc (bsR fr ff L (o + 1)) = allU fr ff L →
          TVm fr ua Lf Lu ff v0 hU 8 sz sa t o (put ua P fu) := fun h =>
        w8V sz sa t o P hP ht0
          (by have hl := congrArg List.length h; simp only [List.length_append, List.length_cons] at hl; omega) ho hoL
          (ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) rfl (by omega) (by omega) (by simp; omega)
            (by rw [List.append_assoc]; exact h))
      refine goM 2 rfl rfl rfl ?_; vrunV FatM_subst
      refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => ?_)
      · -- a backslash at o
        have h92 : byt fr ff o = 92 := by
          try simp only [Int.add_zero] at hc2
          exact of_decide_eq_true ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc2)
        refine goM 3 rfl rfl rfl ?_; vrunV FatM_subst
        refine ite_cases rfl rfl (fun hc3 => ?_) (fun hc3 => ?_)
        · -- from[o + 1] is not zero, so o + 1 < L and the rest is 92 :: c :: …
          have hb1 : BitVec.ofInt 8 (ff (fr + (o + 1))) ≠ 0 := sext8_ne (not_dec_true hc3)
          have hlt1 : o + 1 < L := by
            rcases Int.lt_or_eq_of_le (show o + 1 ≤ L by omega) with h | h
            · exact h
            · exfalso; rw [h] at hb1; exact hb1 hLz
          have hr1 := bsR_succ fr ff L (o + 1) hlt1
          have hall' := hall
          rw [hr, h92, hr1] at hall'
          -- the escape: block 7, then block 8 copying c at o + 1
          have H7 : isSp (byt fr ff (o + 1)) = false → TVm fr ua Lf Lu ff v0 hU 7 sz sa t o (put ua P fu) := fun hs => by
            have he : P ++ byt fr ff (o + 1) :: unesc (bsR fr ff L (o + 1 + 1)) = allU fr ff L := by
              rw [← unesc_esc hs]; exact hall'
            exact w7V sz sa t o _ ho hoL
              (w8V sz sa t (o + 1) P hP ht0
                (by have hl := congrArg List.length he; simp only [List.length_append, List.length_cons] at hl; omega)
                (by omega) (by omega)
                (ih _ (by omega) (t + 1) (o + 1 + 1) (P ++ [byt fr ff (o + 1)]) rfl (by omega) (by omega)
                  (by simp; omega) (by rw [List.append_assoc, List.singleton_append]; exact he)))
          -- a space after the backslash: block 8 copying the backslash at o
          have H8s : isSp (byt fr ff (o + 1)) = true → TVm fr ua Lf Lu ff v0 hU 8 sz sa t o (put ua P fu) := fun hs =>
            H8o (by rw [h92, hr1, ← unesc_sp hs]; exact hall')
          refine goM 4 rfl rfl rfl ?_; vrunV FatM_subst
          refine ite_cases rfl rfl (fun hc4 => ?_) (fun hc4 => ?_)
          · have h32 : byt fr ff (o + 1) = 32 := of_decide_eq_true ((rd_sp _).symm.trans hc4)
            exact jM (H8s (by rw [h32]; rfl)) rfl rfl
          · have h32 : byt fr ff (o + 1) ≠ 32 := of_decide_eq_false ((rd_sp _).symm.trans hc4)
            refine goM 5 rfl rfl rfl ?_; vrunV FatM_subst
            refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
            · have h9 : 9 ≤ byt fr ff (o + 1) := of_decide_eq_true ((rd_ge9 _).symm.trans hc5)
              refine goM 6 rfl rfl rfl ?_; vrunV FatM_subst
              refine ite_cases rfl rfl (fun hc6 => ?_) (fun hc6 => ?_)
              · have h13 : byt fr ff (o + 1) ≤ 13 := of_decide_eq_true ((rd_le13 _).symm.trans hc6)
                exact jM (H8s (isSp_t h9 h13)) rfl rfl
              · have h13 : ¬ byt fr ff (o + 1) ≤ 13 := of_decide_eq_false ((rd_le13 _).symm.trans hc6)
                exact jM (H7 (isSp_f2 h32 (by omega))) rfl rfl
            · have h9 : ¬ 9 ≤ byt fr ff (o + 1) := of_decide_eq_false ((rd_ge9 _).symm.trans hc5)
              exact jM (H7 (isSp_f1 h32 (by omega))) rfl rfl
        · -- from[o + 1] is zero: o + 1 = L, and the backslash is the last byte, kept
          have hz1 : BitVec.ofInt 8 (ff (fr + (o + 1))) = 0 := Brownfield.SL.sext8_eq (dec_false hc3)
          have hL1 : o + 1 = L := by
            rcases Int.lt_or_eq_of_le (show o + 1 ≤ L by omega) with h | h
            · exact absurd hz1 (hLn (o + 1) (by omega) h)
            · exact h
          refine jM (H8o ?_) rfl rfl
          rw [hr, hL1, bsR_end] at hall
          rw [hL1, bsR_end]
          exact hall
      · -- not a backslash: the byte at o is kept
        have hne : byt fr ff o ≠ 92 := by
          try simp only [Int.add_zero] at hc2
          exact of_decide_eq_false ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc2)
        refine jM (H8o ?_) rfl rfl
        rw [hr, unesc_keep hne] at hall
        exact hall
    · -- from[o] is zero: o = L, everything is written, the default (block 9)
      have hz : BitVec.ofInt 8 (ff (fr + o)) = 0 := dec_false hc
      have hoe : o = L := by
        rcases Int.lt_or_eq_of_le hoL' with h | h
        · exact absurd hz (hLn o ho h)
        · exact h
      subst hoe
      have hPa : P = allU fr ff o := by
        rw [bsR_end] at hall
        simpa [unesc] using hall
      subst hPa
      exact jM (H9 t hP) rfl rfl

end

end Brownfield.SM

#print axioms Brownfield.SM.w8V
#print axioms Brownfield.SM.w1V
