/-
  STATUS-vir row 546 stage V1 (PREDICTIONS-SUDO-VALUE-1): sudo's FIXED unescape loop (stage 1's term, TL_unesc_fixed_mc,
  unchanged) WITH user_args's contents. The loop's invariant at block 1 is stage 1's plus the output so far:
  `g = put ua P fu`, `P.length = t` and `P ++ unesc (bsR … o) = allU …` (what is written, then what remains to be written, is
  the whole unescape of from's bytes before its least zero L). The copy COMPRESSES (t is not o), so each trip is one of two
  shapes, chosen by the term's own tests: a byte kept (o → o + 1) or a backslash dropped (o → o + 2). Blocks 9 (NULL in the
  loop) and 11 (while.end) are premises, discharged in V2. GreenUnesc1 is not edited.
-/
import Brownfield.GreenUnesc1
import Brownfield.GreenStrlcpyV1

namespace Brownfield.SU
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ sext8_ne not_dec_true)

/-! ## The spec -/

/-- from's byte j as the term reads it (`ofInt 8`) and block 10 stores it (`toIntU 8`). -/
def byt (fr : Int) (ff : Int → Int) (j : Int) : Nat := (BitVec.ofInt 8 (ff (fr + j))).toNat

/-- D4's C-locale isspace on an unsigned byte: 32, or 9–13. -/
def isSp (c : Nat) : Bool := c == 32 || (decide (9 ≤ c) && decide (c ≤ 13))

/-- sudo's unescape: a backslash before a non-space byte is dropped (that byte kept); every other byte is kept. -/
def unesc : List Nat → List Nat
  | [] => []
  | [b] => [b]
  | b :: c :: r => if b = 92 ∧ isSp c = false then c :: unesc r else b :: unesc (c :: r)

theorem unesc_keep {b : Nat} (hb : b ≠ 92) (r : List Nat) : unesc (b :: r) = b :: unesc r := by
  cases r with
  | nil => rfl
  | cons c r => simp [unesc, hb]

theorem unesc_sp {c : Nat} (hc : isSp c = true) (r : List Nat) : unesc (92 :: c :: r) = 92 :: unesc (c :: r) := by
  simp [unesc, hc]

theorem unesc_esc {c : Nat} (hc : isSp c = false) (r : List Nat) : unesc (92 :: c :: r) = c :: unesc r := by
  simp [unesc, hc]

/-- k of from's bytes from index o. -/
def bsN (fr : Int) (ff : Int → Int) : Nat → Int → List Nat
  | 0, _ => []
  | k + 1, o => byt fr ff o :: bsN fr ff k (o + 1)

/-- from's bytes from o up to (not including) L. -/
def bsR (fr : Int) (ff : Int → Int) (L o : Int) : List Nat := bsN fr ff (L - o).toNat o

theorem bsR_succ (fr : Int) (ff : Int → Int) (L o : Int) (h : o < L) :
    bsR fr ff L o = byt fr ff o :: bsR fr ff L (o + 1) := by
  unfold bsR
  have : (L - o).toNat = (L - (o + 1)).toNat + 1 := by omega
  rw [this]; rfl

theorem bsR_end (fr : Int) (ff : Int → Int) (L : Int) : bsR fr ff L L = [] := by
  unfold bsR; rw [Int.sub_self]; rfl

/-- The whole output: the unescape of from's bytes before L. -/
def allU (fr : Int) (ff : Int → Int) (L : Int) : List Nat := unesc (bsR fr ff L 0)

/-- user_args holding P from its base, fu beyond. -/
def put (ua : Int) (P : List Nat) (fu : Int → Int) : Int → Int :=
  fun a => if ua ≤ a ∧ a < ua + P.length then ((P.getD (a - ua).toNat 0 : Nat) : Int) else fu a

theorem put_nil (ua : Int) (fu : Int → Int) : put ua [] fu = fu := by
  funext a; simp only [put, List.length_nil]; rw [if_neg (by omega)]

/-- UV3's put lemma: one store at the next cell extends P by that byte. -/
theorem put_snoc (ua : Int) (P : List Nat) (fu : Int → Int) (x : Nat) {t : Int} (hP : (P.length : Int) = t) :
    put ua (P ++ [x]) fu = Function.update (put ua P fu) (ua + t) (x : Int) := by
  funext a
  by_cases ha : a = ua + t
  · subst ha
    rw [Function.update_self]
    simp only [put, List.length_append, List.length_singleton]
    rw [if_pos (by push_cast; omega)]
    have hk : (ua + t - ua).toNat = P.length := by omega
    rw [hk, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [Function.update_of_ne ha]
    simp only [put, List.length_append, List.length_singleton]
    by_cases h1 : ua ≤ a ∧ a < ua + P.length
    · have hk : (a - ua).toNat < P.length := by omega
      rw [if_pos (by push_cast; omega), if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hk]
    · rw [if_neg (by push_cast; omega), if_neg h1]

/-! ## The tests read back (UV4): one lemma, each instance decided over the 256 bytes -/

theorem rd8 {f : BitVec 8 → Bool} {g : Nat → Bool} (h : ∀ n : Fin 256, f (BitVec.ofFin n) = g n.val) (x : BitVec 8) :
    f x = g x.toNat := h x.toFin

theorem rd_bs (x : BitVec 8) : decide (BitVec.signExtend 32 x = 92#32) = decide (x.toNat = 92) :=
  rd8 (f := fun x => decide (BitVec.signExtend 32 x = 92#32)) (g := fun k => decide (k = 92)) (by decide +kernel) x
theorem rd_sp (x : BitVec 8) : decide (BitVec.setWidth 32 x = 32#32) = decide (x.toNat = 32) :=
  rd8 (f := fun x => decide (BitVec.setWidth 32 x = 32#32)) (g := fun k => decide (k = 32)) (by decide +kernel) x
theorem rd_ge9 (x : BitVec 8) : (9#32).sle (BitVec.setWidth 32 x) = decide (9 ≤ x.toNat) :=
  rd8 (f := fun x => (9#32).sle (BitVec.setWidth 32 x)) (g := fun k => decide (9 ≤ k)) (by decide +kernel) x
theorem rd_le13 (x : BitVec 8) : (BitVec.setWidth 32 x).sle 13#32 = decide (x.toNat ≤ 13) :=
  rd8 (f := fun x => (BitVec.setWidth 32 x).sle 13#32) (g := fun k => decide (k ≤ 13)) (by decide +kernel) x

theorem isSp_t {c : Nat} (h1 : 9 ≤ c) (h2 : c ≤ 13) : isSp c = true := by simp [isSp, h1, h2]
theorem isSp_f1 {c : Nat} (h0 : c ≠ 32) (h1 : c < 9) : isSp c = false := by simp [isSp, h0]; omega
theorem isSp_f2 {c : Nat} (h0 : c ≠ 32) (h2 : 13 < c) : isSp c = false := by simp [isSp, h0]; omega

theorem dec_false {p : Prop} [Decidable p] (h : (!decide p) = false) : p := by simpa using h

/-- The room check, `size − (to − user_args) < 1` read unsigned: when it is TRUE and 0 ≤ t ≤ D, then t = D. -/
theorem room_ge {x : BitVec 64} {t : Int} (h0 : 0 ≤ t) (ht : t ≤ x.toNat)
    (hb : BitVec.ult (x - BitVec.ofInt 64 (t - 0)) (BitVec.ofNat 64 1) = true) : t = x.toNat := by
  have hlt := x.isLt
  have htn : (BitVec.ofInt 64 (t - 0)).toNat = t.toNat := by
    rw [BitVec.toNat_ofInt, Int.sub_zero, Int.emod_eq_of_lt h0 (by omega)]
  simp only [BitVec.ult, BitVec.toNat_sub, htn, BitVec.toNat_ofNat, decide_eq_true_eq] at hb
  omega

/-! ## The value triples -/

/-- The value post: the result is v0, from unchanged, user_args holds hU. -/
def PostV (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (v0 : Atom₂) (hU : Int → Int) : Atom₂ → Assn :=
  fun v σ => v = v0 ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu hU) σ

/-- The value triple from block k's entry, with user_args's contents g. -/
def TV (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (v0 : Atom₂) (hU : Int → Int) (k : Nat) (sz sa : BitVec 64)
    (t o r : Int) (fl : Bool) (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatU (sU k sz sa t o r ua fr fl)) (PostV fr ua Lf Lu ff v0 hU)

/-- H9V: block 9 (NULL in the loop) at t = D, with P a proper prefix of the whole output. Discharged in V2. -/
def H9V (fr ua : Int) (Lf Lu : Nat) (ff fu : Int → Int) (L : Int) (v0 : Atom₂) (hU : Int → Int) (sz sa : BitVec 64)
    (r : Int) (fl : Bool) : Prop :=
  ∀ (t o : Int) (P q : List Nat), (P.length : Int) = t → t = sa.toNat → q ≠ [] → P ++ q = allU fr ff L →
    TV fr ua Lf Lu ff v0 hU 9 sz sa t o r fl (put ua P fu)

/-- H11V: block 11 (while.end) at from's zero, with the whole output written. Discharged in V2. -/
def H11V (fr ua : Int) (Lf Lu : Nat) (ff fu : Int → Int) (L : Int) (v0 : Atom₂) (hU : Int → Int) (sz sa : BitVec 64)
    (r : Int) (fl : Bool) : Prop :=
  ∀ t : Int, ((allU fr ff L).length : Int) = t → t ≤ sa.toNat →
    TV fr ua Lf Lu ff v0 hU 11 sz sa t L r fl (put ua (allU fr ff L) fu)

section
variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {L : Int} {v0 : Atom₂} {hU : Int → Int}

/-- Block 7 (if.then): `from++` past the backslash, then block 8 at o + 1 (stage 1's u7, for the value post). -/
theorem u7V (sz sa : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) (ho : 0 ≤ o) (hoL : o < Lf)
    (H : TV fr ua Lf Lu ff v0 hU 8 sz sa t (o + 1) r fl g) : TV fr ua Lf Lu ff v0 hU 7 sz sa t o r fl g := by
  unfold TV at *; refine goU 7 rfl rfl rfl ?_; vrunV FatU_subst
  exact jU H rfl rfl

/-- Block 8, the join: NULL at t = D (H9V, with the byte at o still to write), or block 10's store of byt o at t and back to
  block 1 at (t + 1, o + 1) with P extended by that byte (H1). -/
theorem u8V (sz sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (r : Int) (fl : Bool)
    (H9 : H9V fr ua Lf Lu ff fu L v0 hU sz sa r fl) (t o : Int) (P : List Nat) (hP : (P.length : Int) = t) (h0 : 0 ≤ t)
    (ht : t ≤ sa.toNat) (ho : 0 ≤ o) (hoL : o < Lf) (hall : P ++ byt fr ff o :: unesc (bsR fr ff L (o + 1)) = allU fr ff L)
    (H1 : t < sa.toNat → TV fr ua Lf Lu ff v0 hU 1 sz sa (t + 1) (o + 1) r fl (put ua (P ++ [byt fr ff o]) fu)) :
    TV fr ua Lf Lu ff v0 hU 8 sz sa t o r fl (put ua P fu) := by
  unfold TV; refine goU 8 rfl rfl rfl ?_; vrunV FatU_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jU (H9 t o P _ hP (room_ge h0 ht hc) (List.cons_ne_nil _ _) hall) rfl rfl
  · have htl : t < sa.toNat := room_lt h0 ht hc
    refine goU 10 rfl rfl rfl ?_; vrunV FatU_subst
    have H := H1 htl
    rw [put_snoc ua P fu (byt fr ff o) (t := (P.length : Int)) rfl] at H
    exact jU H rfl rfl

/-- UV1: the loop at block 1 with the value invariant, by strong induction on L − o (stage 1's u1, with P). -/
theorem u1V (sz sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (hL0 : 0 ≤ L) (hLL : L < (Lf : Int))
    (hLz : BitVec.ofInt 8 (ff (fr + L)) = 0) (hLn : NoZ fr ff L) (r : Int) (fl : Bool)
    (H9 : H9V fr ua Lf Lu ff fu L v0 hU sz sa r fl) (H11 : H11V fr ua Lf Lu ff fu L v0 hU sz sa r fl) :
    ∀ (m : Nat) (t o : Int) (P : List Nat), m = (L - o).toNat → 0 ≤ o → o ≤ L → 0 ≤ t → (P.length : Int) = t →
      t ≤ sa.toNat → P ++ unesc (bsR fr ff L o) = allU fr ff L →
      TV fr ua Lf Lu ff v0 hU 1 sz sa t o r fl (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P hm ho hoL' ht0 hP htD hall
    have hoL : o < Lf := by omega
    unfold TV; refine goU 1 rfl rfl rfl ?_; vrunV FatU_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- from[o] is not zero, so o < L
      have hb : BitVec.ofInt 8 (ff (fr + o)) ≠ 0 := not_dec_true hc
      have hlt : o < L := by
        rcases Int.lt_or_eq_of_le hoL' with h | h
        · exact h
        · exfalso; subst h; exact hb hLz
      have hr := bsR_succ fr ff L o hlt
      -- every arrival at block 8 that copies the byte at o
      have H8o : P ++ byt fr ff o :: unesc (bsR fr ff L (o + 1)) = allU fr ff L →
          TV fr ua Lf Lu ff v0 hU 8 sz sa t o r fl (put ua P fu) := fun h =>
        u8V sz sa hsz r fl H9 t o P hP ht0 htD ho hoL h
          (fun htl => ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) rfl (by omega) (by omega) (by omega)
            (by simp; omega) (by omega) (by rw [List.append_assoc]; exact h))
      refine goU 2 rfl rfl rfl ?_; vrunV FatU_subst
      refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => ?_)
      · -- a backslash at o
        have h92 : byt fr ff o = 92 := by
          try simp only [Int.add_zero] at hc2
          exact of_decide_eq_true ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc2)
        refine goU 3 rfl rfl rfl ?_; vrunV FatU_subst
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
          have H7 : isSp (byt fr ff (o + 1)) = false → TV fr ua Lf Lu ff v0 hU 7 sz sa t o r fl (put ua P fu) := fun hs =>
            u7V sz sa t o r fl _ ho hoL
              (u8V sz sa hsz r fl H9 t (o + 1) P hP ht0 htD (by omega) (by omega)
                (by rw [← unesc_esc hs]; exact hall')
                (fun htl => ih _ (by omega) (t + 1) (o + 1 + 1) (P ++ [byt fr ff (o + 1)]) rfl (by omega) (by omega)
                  (by omega) (by simp; omega) (by omega)
                  (by rw [List.append_assoc, List.singleton_append, ← unesc_esc hs]; exact hall')))
          -- a space after the backslash: block 8 copying the backslash at o
          have H8s : isSp (byt fr ff (o + 1)) = true → TV fr ua Lf Lu ff v0 hU 8 sz sa t o r fl (put ua P fu) := fun hs =>
            H8o (by rw [h92, hr1, ← unesc_sp hs]; exact hall')
          refine goU 4 rfl rfl rfl ?_; vrunV FatU_subst
          refine ite_cases rfl rfl (fun hc4 => ?_) (fun hc4 => ?_)
          · have h32 : byt fr ff (o + 1) = 32 := of_decide_eq_true ((rd_sp _).symm.trans hc4)
            exact jU (H8s (by rw [h32]; rfl)) rfl rfl
          · have h32 : byt fr ff (o + 1) ≠ 32 := of_decide_eq_false ((rd_sp _).symm.trans hc4)
            refine goU 5 rfl rfl rfl ?_; vrunV FatU_subst
            refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
            · have h9 : 9 ≤ byt fr ff (o + 1) := of_decide_eq_true ((rd_ge9 _).symm.trans hc5)
              refine goU 6 rfl rfl rfl ?_; vrunV FatU_subst
              refine ite_cases rfl rfl (fun hc6 => ?_) (fun hc6 => ?_)
              · have h13 : byt fr ff (o + 1) ≤ 13 := of_decide_eq_true ((rd_le13 _).symm.trans hc6)
                exact jU (H8s (isSp_t h9 h13)) rfl rfl
              · have h13 : ¬ byt fr ff (o + 1) ≤ 13 := of_decide_eq_false ((rd_le13 _).symm.trans hc6)
                exact jU (H7 (isSp_f2 h32 (by omega))) rfl rfl
            · have h9 : ¬ 9 ≤ byt fr ff (o + 1) := of_decide_eq_false ((rd_ge9 _).symm.trans hc5)
              exact jU (H7 (isSp_f1 h32 (by omega))) rfl rfl
        · -- from[o + 1] is zero: o + 1 = L, and the backslash is the last byte, kept
          have hz1 : BitVec.ofInt 8 (ff (fr + (o + 1))) = 0 := Brownfield.SL.sext8_eq (dec_false hc3)
          have hL1 : o + 1 = L := by
            rcases Int.lt_or_eq_of_le (show o + 1 ≤ L by omega) with h | h
            · exact absurd hz1 (hLn (o + 1) (by omega) h)
            · exact h
          refine jU (H8o ?_) rfl rfl
          rw [hr, hL1, bsR_end] at hall
          rw [hL1, bsR_end]
          exact hall
      · -- not a backslash: the byte at o is kept
        have hne : byt fr ff o ≠ 92 := by
          try simp only [Int.add_zero] at hc2
          exact of_decide_eq_false ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc2)
        refine jU (H8o ?_) rfl rfl
        rw [hr, unesc_keep hne] at hall
        exact hall
    · -- from[o] is zero: o = L, everything is written, block 11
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
      exact jU (H11 t hP htD) rfl rfl

end

end Brownfield.SU

#print axioms Brownfield.SU.put_snoc
#print axioms Brownfield.SU.u8V
#print axioms Brownfield.SU.u1V
