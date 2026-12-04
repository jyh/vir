/-
  STATUS-vir row 709 step 4, value stage CV1 (PREDICTIONS-CARES-VALUE-1, 1cd64e2): p2's writer's two INNER loops with their
  values, over T's UNMODIFIED --movechk term (TL_cares_encode_fixed_mc.lean). The count loop (block 8) counts one label's bytes,
  escapes applied (`lab`); the copy loop (block 19) writes them to q0. Each carries its exit as a premise, with the label's final
  count (C) or contents (Wf) and the rest (Rst) fixed; CV2 discharges them. The one hypothesis added to safety's d8/d19 is NoZ:
  z is name's FIRST zero.
-/
import Brownfield.GreenCaresSafe
import Brownfield.GreenUnescV1

namespace Brownfield.CS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ sext8_ne sext8_eq not_dec_true)
open Brownfield.SU (PostV bsR bsR_succ bsR_end byt put put_snoc rd8 rd_bs dec_false)

/-! ## The spec: one label's scan -/

/-- One label's scan over name's bytes before its first zero: a '.' (46) stops it; a backslash (92) with a next byte keeps that
  byte (both consumed); any other byte, and a final backslash, is kept. `.1` is the label, `.2` the rest (from the '.', or []). -/
def lab : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [b] => if b = 46 then ([], [b]) else ([b], [])
  | b :: c :: r =>
    if b = 46 then ([], b :: c :: r)
    else if b = 92 then (c :: (lab r).1, (lab r).2)
    else (b :: (lab (c :: r)).1, (lab (c :: r)).2)

/-- Helper 1: a byte that is not '.' is kept when no escape follows (not a backslash, or a backslash ending the bytes). -/
theorem lab_keep {b : Nat} (h46 : b ≠ 46) (r : List Nat) (h : b ≠ 92 ∨ r = []) :
    lab (b :: r) = (b :: (lab r).1, (lab r).2) := by
  cases r with
  | nil => simp [lab, h46]
  | cons c r =>
    have h92 : b ≠ 92 := by simpa using h
    simp [lab, h46, h92]

/-- Helper 2: a '.' stops the scan. -/
theorem lab_dot (r : List Nat) : lab (46 :: r) = ([], 46 :: r) := by
  cases r <;> simp [lab]

/-- Helper 3: a backslash with a next byte keeps that byte and consumes both. -/
theorem lab_esc (c : Nat) (r : List Nat) : lab (92 :: c :: r) = (c :: (lab r).1, (lab r).2) := by
  simp [lab]

/-- The '.' test read back (rd_bs's shape at 46). -/
theorem rd_dot (x : BitVec 8) : decide (BitVec.signExtend 32 x = 46#32) = decide (x.toNat = 46) :=
  rd8 (f := fun x => decide (BitVec.signExtend 32 x = 46#32)) (g := fun k => decide (k = 46)) (by decide +kernel) x

/-! ## The value triple -/

/-- The value triple from block n's entry (safety's TC into sudo's PostV), with q0's contents g. -/
def TCV (name q0 : Int) (Ln Lq : Nat) (fn : Int → Int) (v0 : Atom₂) (hU : Int → Int) (n : Nat) (rv : BitVec 32)
    (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) : Prop :=
  Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq g) (.app FatC (sC n rv ln t m p q0 name b15 b31))
    (PostV name q0 Ln Lq fn v0 hU)

section
variable (name q0 : Int) (Ln Lq : Nat) (fn : Int → Int) (v0 : Atom₂) (hU : Int → Int)

/-- CW1, the COUNT loop at block 8 by strong induction on z − p, with len = ofNat 64 c: the scan from p adds its label's length
  to c (giving C) and leaves Rst. Its exit (block 10 false: a zero at p, so p = z by NoZ, or a '.') is the premise H16. -/
theorem c8V (rv : BitVec 32) (t m : Int) (b31 : Bool) (g : Int → Int) (z : Int) (hzL : z < (Ln : Int))
    (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z) (C : Nat) (Rst : List Nat)
    (H16 : ∀ (p : Int) (b15 : Bool), bsR name fn z p = Rst → m ≤ p → p ≤ z →
      TCV name q0 Ln Lq fn v0 hU 16 rv (BitVec.ofNat 64 C) t m p b15 b31 g) :
    ∀ (k : Nat) (ln : BitVec 64) (c : Nat) (p : Int) (b15 : Bool), k = (z - p).toNat → 0 ≤ p → m ≤ p → p ≤ z →
      ln = BitVec.ofNat 64 c → c + (lab (bsR name fn z p)).1.length = C → (lab (bsR name fn z p)).2 = Rst →
      TCV name q0 Ln Lq fn v0 hU 8 rv ln t m p b15 b31 g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ln c p b15 hk hp hmp hpz hln hC hR
    have hpL : p < (Ln : Int) := by omega
    unfold TCV; refine goC 8 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · have hb : BitVec.ofInt 8 (fn (name + p)) ≠ 0 := sext8_ne (not_dec_true hc)
      have hpz' : p < z := by
        rcases Int.lt_or_eq_of_le hpz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      have hr := bsR_succ name fn z p hpz'
      -- the count and the advance, from block 14 with p' (p, or p + 1 after an escape)
      have H14 : ∀ (p' : Int) (b15' : Bool), p ≤ p' → p' < z →
          c + 1 + (lab (bsR name fn z (p' + 1))).1.length = C → (lab (bsR name fn z (p' + 1))).2 = Rst →
          TCV name q0 Ln Lq fn v0 hU 14 rv ln t m p' b15' b31 g := fun p' b15' h1 h2 hC' hR' => by
        have hp'L : p' < (Ln : Int) := by omega
        unfold TCV; refine goC 14 rfl rfl rfl ?_; vrunV FatC_subst
        refine goC 15 rfl rfl rfl ?_; vrunV FatC_subst
        exact jC (ih _ (by omega) _ (c + 1) (p' + 1) _ rfl (by omega) (by omega) (by omega)
          (by rw [hln, BitVec.ofNat_add]; rfl) hC' hR') rfl rfl
      refine goC 9 rfl rfl rfl ?_; vrunV FatC_subst
      refine goC 10 rfl rfl rfl ?_; vrunV FatC_subst
      refine ite_cases rfl rfl (fun hc10 => ?_) (fun hc10 => ?_)
      · -- not a '.'
        have hn : ¬ (BitVec.signExtend 32 (BitVec.ofInt 8 (fn (name + p))) = 46#32) := not_dec_true hc10
        have h46 : byt name fn p ≠ 46 := fun h => hn (of_decide_eq_true ((rd_dot _).trans (decide_eq_true h)))
        refine goC 11 rfl rfl rfl ?_; vrunV FatC_subst
        refine ite_cases rfl rfl (fun hc11 => ?_) (fun hc11 => ?_)
        · -- a backslash
          have h92 : byt name fn p = 92 := of_decide_eq_true ((rd_bs _).symm.trans hc11)
          refine goC 12 rfl rfl rfl ?_; vrunV FatC_subst
          refine ite_cases rfl rfl (fun hc1 => ?_) (fun hc1 => ?_)
          · -- an escape: p + 1 < z, the byte at p + 1 is the label's
            have hb1 : BitVec.ofInt 8 (fn (name + (p + 1))) ≠ 0 := sext8_ne (not_dec_true hc1)
            have hp1z : p + 1 < z := by
              rcases Int.lt_or_eq_of_le (show p + 1 ≤ z by omega) with h | h
              · exact h
              · exfalso; rw [h] at hb1; exact hb1 hz0
            have hr1 := bsR_succ name fn z (p + 1) hp1z
            rw [hr, h92, hr1, lab_esc] at hC hR
            simp only [List.length_cons] at hC
            refine goC 13 rfl rfl rfl ?_; vrunV FatC_subst
            exact jC (H14 (p + 1) _ (by omega) hp1z (by omega) hR) rfl rfl
          · -- a final backslash: p + 1 = z, kept
            have hz1 : BitVec.ofInt 8 (fn (name + (p + 1))) = 0 := sext8_eq (dec_false hc1)
            have hL1 : p + 1 = z := by
              rcases Int.lt_or_eq_of_le (show p + 1 ≤ z by omega) with h | h
              · exact absurd hz1 (hnz (p + 1) (by omega) h)
              · exact h
            rw [hr, lab_keep h46 _ (Or.inr (by rw [hL1, bsR_end]))] at hC hR
            simp only [List.length_cons] at hC
            exact jC (H14 p _ (Int.le_refl p) hpz' (by omega) hR) rfl rfl
        · -- not a backslash: kept
          have h92 : byt name fn p ≠ 92 := of_decide_eq_false ((rd_bs _).symm.trans hc11)
          rw [hr, lab_keep h46 _ (Or.inl h92)] at hC hR
          simp only [List.length_cons] at hC
          exact jC (H14 p _ (Int.le_refl p) hpz' (by omega) hR) rfl rfl
      · -- a '.': the label ends here, at p
        have h46 : byt name fn p = 46 := of_decide_eq_true ((rd_dot _).symm.trans (decide_eq_true (dec_false hc10)))
        have hR' := hR
        rw [hr, h46, lab_dot] at hC hR'
        simp only [List.length_nil, Nat.add_zero] at hC
        rw [← h46, ← hr] at hR'
        subst hC; subst hln
        exact jC (H16 p _ hR' hmp hpz) rfl rfl
    · -- a zero at p: p = z by NoZ, the label ends at z
      have hz : BitVec.ofInt 8 (fn (name + p)) = 0 := sext8_eq (dec_false hc)
      have hpe : p = z := by
        rcases Int.lt_or_eq_of_le hpz with h | h
        · exact absurd hz (hnz p hp h)
        · exact h
      subst hpe
      rw [bsR_end] at hC hR
      simp only [lab, List.length_nil, Nat.add_zero] at hC hR
      subst hC; subst hln
      refine goC 10 rfl rfl rfl ?_; vrunV FatC_subst
      exact jC (H16 p _ (by rw [bsR_end, ← hR]) hmp (Int.le_refl p)) rfl rfl

/-- CW1, the COPY loop at block 19 by strong induction on z − p: q0 holds `put q0 W fq` with |W| = t, and W followed by the
  scan's label from p is Wf. The copy (block 25) stores byt p' at t and extends W by it (put_snoc). Its exit (block 21 false) is
  the premise H27, with q0 holding Wf. -/
theorem c19V (rv : BitVec 32) (ln : BitVec 64) (m : Int) (b15 : Bool) (hm : 0 ≤ m) (z : Int) (hzL : z < (Ln : Int))
    (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z) (hroom : z + 2 ≤ (Lq : Int)) (fq : Int → Int)
    (Wf Rst : List Nat)
    (H27 : ∀ (t p : Int) (b31 : Bool), (Wf.length : Int) = t → bsR name fn z p = Rst → 0 ≤ t → t ≤ p + 1 → m ≤ p →
      p ≤ z → TCV name q0 Ln Lq fn v0 hU 27 rv ln t m p b15 b31 (put q0 Wf fq)) :
    ∀ (k : Nat) (t p : Int) (b31 : Bool) (W : List Nat), k = (z - p).toNat → m ≤ p → p ≤ z → 0 ≤ t → t ≤ p + 1 →
      (W.length : Int) = t → W ++ (lab (bsR name fn z p)).1 = Wf → (lab (bsR name fn z p)).2 = Rst →
      TCV name q0 Ln Lq fn v0 hU 19 rv ln t m p b15 b31 (put q0 W fq) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t p b31 W hk hmp hpz ht0 htp hW hWf hR
    have hp : 0 ≤ p := by omega
    have hpL : p < (Ln : Int) := by omega
    unfold TCV; refine goC 19 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · have hb : BitVec.ofInt 8 (fn (name + p)) ≠ 0 := sext8_ne (not_dec_true hc)
      have hpz' : p < z := by
        rcases Int.lt_or_eq_of_le hpz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      have hr := bsR_succ name fn z p hpz'
      -- the copy and the advance, from block 25 with p' (p, or p + 1 after an escape), p' < z
      have H25 : ∀ (p' : Int) (b31' : Bool), p ≤ p' → p' < z → t ≤ p' + 1 →
          W ++ [byt name fn p'] ++ (lab (bsR name fn z (p' + 1))).1 = Wf → (lab (bsR name fn z (p' + 1))).2 = Rst →
          TCV name q0 Ln Lq fn v0 hU 25 rv ln t m p' b15 b31' (put q0 W fq) := fun p' b31' h1 h2 h3 hWf' hR' => by
        have hp'L : p' < (Ln : Int) := by omega
        have htL : t < (Lq : Int) := by omega
        unfold TCV; refine goC 25 rfl rfl rfl ?_; vrunV FatC_subst
        refine goC 26 rfl rfl rfl ?_; vrunV FatC_subst
        have H := ih _ (by omega) (t + 1) (p' + 1) b31' (W ++ [byt name fn p']) rfl (by omega) (by omega) (by omega)
          (by omega) (by simp; omega) hWf' hR'
        rw [put_snoc q0 W fq (byt name fn p') hW] at H
        exact jC H rfl rfl
      refine goC 20 rfl rfl rfl ?_; vrunV FatC_subst
      refine goC 21 rfl rfl rfl ?_; vrunV FatC_subst
      refine ite_cases rfl rfl (fun hc21 => ?_) (fun hc21 => ?_)
      · -- not a '.'
        have hn : ¬ (BitVec.signExtend 32 (BitVec.ofInt 8 (fn (name + p))) = 46#32) := not_dec_true hc21
        have h46 : byt name fn p ≠ 46 := fun h => hn (of_decide_eq_true ((rd_dot _).trans (decide_eq_true h)))
        refine goC 22 rfl rfl rfl ?_; vrunV FatC_subst
        refine ite_cases rfl rfl (fun hc22 => ?_) (fun hc22 => ?_)
        · -- a backslash
          have h92 : byt name fn p = 92 := of_decide_eq_true ((rd_bs _).symm.trans hc22)
          refine goC 23 rfl rfl rfl ?_; vrunV FatC_subst
          refine ite_cases rfl rfl (fun hc1 => ?_) (fun hc1 => ?_)
          · -- an escape: copy the byte at p + 1
            have hb1 : BitVec.ofInt 8 (fn (name + (p + 1))) ≠ 0 := sext8_ne (not_dec_true hc1)
            have hp1z : p + 1 < z := by
              rcases Int.lt_or_eq_of_le (show p + 1 ≤ z by omega) with h | h
              · exact h
              · exfalso; rw [h] at hb1; exact hb1 hz0
            have hr1 := bsR_succ name fn z (p + 1) hp1z
            rw [hr, h92, hr1, lab_esc] at hWf hR
            refine goC 24 rfl rfl rfl ?_; vrunV FatC_subst
            exact jC (H25 (p + 1) _ (by omega) hp1z (by omega) (by simpa using hWf) hR) rfl rfl
          · -- a final backslash: p + 1 = z, copied
            have hz1 : BitVec.ofInt 8 (fn (name + (p + 1))) = 0 := sext8_eq (dec_false hc1)
            have hL1 : p + 1 = z := by
              rcases Int.lt_or_eq_of_le (show p + 1 ≤ z by omega) with h | h
              · exact absurd hz1 (hnz (p + 1) (by omega) h)
              · exact h
            rw [hr, lab_keep h46 _ (Or.inr (by rw [hL1, bsR_end]))] at hWf hR
            exact jC (H25 p _ (Int.le_refl p) hpz' htp (by simpa using hWf) hR) rfl rfl
        · -- not a backslash: copied
          have h92 : byt name fn p ≠ 92 := of_decide_eq_false ((rd_bs _).symm.trans hc22)
          rw [hr, lab_keep h46 _ (Or.inl h92)] at hWf hR
          exact jC (H25 p _ (Int.le_refl p) hpz' htp (by simpa using hWf) hR) rfl rfl
      · -- a '.': the label ends here, at p
        have h46 : byt name fn p = 46 := of_decide_eq_true ((rd_dot _).symm.trans (decide_eq_true (dec_false hc21)))
        have hR' := hR
        rw [hr, h46, lab_dot] at hWf hR'
        simp only [List.append_nil] at hWf
        rw [← h46, ← hr] at hR'
        subst hWf
        exact jC (H27 t p _ hW hR' ht0 htp hmp hpz) rfl rfl
    · -- a zero at p: p = z by NoZ
      have hz : BitVec.ofInt 8 (fn (name + p)) = 0 := sext8_eq (dec_false hc)
      have hpe : p = z := by
        rcases Int.lt_or_eq_of_le hpz with h | h
        · exact absurd hz (hnz p hp h)
        · exact h
      subst hpe
      rw [bsR_end] at hWf hR
      simp only [lab, List.append_nil] at hWf hR
      subst hWf
      refine goC 21 rfl rfl rfl ?_; vrunV FatC_subst
      exact jC (H27 t p _ hW (by rw [bsR_end, ← hR]) ht0 htp hmp (Int.le_refl p)) rfl rfl

end

end Brownfield.CS

#print axioms Brownfield.CS.c8V
#print axioms Brownfield.CS.c19V
