/- STATUS-vir row 792 S3c-2a PROBE 9 (never a proof): the block-11 poison join by hand with byte8_le8, then vrunVWSP on the rest (bf-734, bf-735). -/
import Brownfield.GreenCaresWholeJS3c1
import Brownfield.S2B.StepS   -- bf-726: vrunVWS lives here

namespace Brownfield.WJ
open VIRC VIRL1 VIRL2
open Brownfield.SL (not_dec_true)
open Brownfield.SU (put dec_false)

/-- A store into a cell P already holds (q + k folded into one offset j, so it matches before or after simp adds them). -/
theorem put_set_j (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (n : Nat) (h0 : 0 ≤ j) (hl : j < P.length) :
    Function.update (put ua P g) (ua + j) (n : Int) = put ua (P.set j.toNat n) g := by
  funext a
  by_cases ha : a = ua + j
  · subst ha
    rw [Function.update_self]
    simp only [put, List.length_set]
    rw [if_pos (by omega)]
    have hk : (ua + j - ua).toNat = j.toNat := by omega
    rw [hk, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    simp
  · rw [Function.update_of_ne ha]
    simp only [put, List.length_set]
    by_cases h1 : ua ≤ a ∧ a < ua + P.length
    · rw [if_pos h1, if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (by omega)]
    · rw [if_neg h1, if_neg h1]

/-- The same for an Int value that is not written as a cast (T's literal stores `0`, `1`). -/
theorem put_set_jI (ua : Int) (P : List Nat) (g : Int → Int) (j v : Int) (hv : 0 ≤ v) (h0 : 0 ≤ j) (hl : j < P.length) :
    Function.update (put ua P g) (ua + j) v = put ua (P.set j.toNat v.toNat) g := by
  have h := put_set_j ua P g j v.toNat h0 hl
  rw [Int.toNat_of_nonneg hv] at h
  exact h

/-- A read of a cell P holds. -/
theorem put_get_j (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (h0 : 0 ≤ j) (hl : j < P.length) :
    put ua P g (ua + j) = ((P.getD j.toNat 0 : Nat) : Int) := by
  simp only [put]
  rw [if_pos (by omega)]
  have hk : (ua + j - ua).toNat = j.toNat := by omega
  rw [hk]

/-- The QID's low byte, in the stepper's form (block 10). -/
theorem qid_lo (x : BitVec 16) :
    (BitVec.setWidth WPair.p8_32.lo.n (Bin.and.ap (BitVec.setWidth WPair.p16_32.hi.n x) 255#Width.w32.n)).toNat
      = x.toNat % 256 := by
  show (BitVec.setWidth 8 ((BitVec.setWidth 32 x) &&& 255#32)).toNat = x.toNat % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h255]
  have hx := x.isLt
  omega

/-- The QID's high byte, in the stepper's form (block 10): an arithmetic shift of a clear msb is a logical one. -/
theorem qid_hi (x : BitVec 16) :
    (BitVec.setWidth WPair.p8_32.lo.n
      (Bin.and.ap ((BitVec.setWidth WPair.p16_32.hi.n x).sshiftRight (8#Width.w32.n).toNat) 255#Width.w32.n)).toNat
      = x.toNat / 256 % 256 := by
  show (BitVec.setWidth 8 (((BitVec.setWidth 32 x).sshiftRight 8) &&& 255#32)).toNat = x.toNat / 256 % 256
  have hm : (BitVec.setWidth 32 x).msb = false := by
    simp [BitVec.msb_setWidth]
  rw [BitVec.sshiftRight_eq_of_msb_false hm]
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  omega

/-- Fold the stepper's stores into `put` and read its loads (probe 5, bf-725). -/
macro "vfoldP" : tactic => `(tactic| simp (disch := first | omega | simp) only [Brownfield.WJ.put_set_j,
  Brownfield.WJ.put_set_jI, Brownfield.WJ.put_get_j, Int.toNat_natCast, List.set_cons_zero, List.set_cons_succ,
  List.getD_cons_zero, List.getD_cons_succ, Int.reduceAdd, Int.reduceToNat])

/-- A stored byte is at most 255 (bf-728: block 11 reads back the byte block 10 stored, a `setWidth 8 … .toNat`, and the
  poison join's discharge could not bound it). -/
theorem byte8_le (y : BitVec WPair.p8_32.lo.n) : ((y.toNat : Nat) : Int) ≤ 255 := by
  have h : y.toNat < 256 := y.isLt
  omega

/-- The same at the literal width 8: the discharge's simp unfolds `WPair.p8_32.lo.n` first (probe 7, bf-733). -/
theorem byte8_le8 (y : BitVec 8) : ((y.toNat : Nat) : Int) ≤ 255 := by
  have h : y.toNat < 256 := y.isLt
  omega

syntax "vstepVWSP " ident : tactic
macro_rules
  | `(tactic| vstepVWSP $h) => `(tactic| first
      | vstepVWS $h
      | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, Brownfield.WJ.byte8_le, Brownfield.WJ.byte8_le8, WPair.lo, WPair.hi, Width.n] <;> vomega)))

syntax "vrunVWSP " ident : tactic
macro_rules
  | `(tactic| vrunVWSP $h) => `(tactic| ((try vnorm $h); repeat (any_goals (first | (vstepVWSP $h; try vnorm $h) | vfoldP))))

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
theorem hdrW_probe9 (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (g gB gL : Int → Int) (hroom : 12 ≤ (Lc : Int))
    (H15 : ∀ b2 b11 : Nat, b2 = (if s_rd_addr = 0#32 then 0 else 1) → b11 = (if s_max_udp_size_addr = 0#32 then 0 else 1) →
      TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 15 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 0 s_name_addr s_p s_48 s_65
        (put call [s_id_addr.toNat / 256 % 256, s_id_addr.toNat % 256, b2, 0, 0, 1, 0, 0, 0, 0, 0, b11] g) gB gL) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 10 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 0 s_name_addr s_p s_48 s_65 (put call [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] g) gB gL := by
  unfold TWV; refine goWj 10 rfl rfl rfl ?_; vrunVWSP FatWj_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · -- rd ≠ 0: block 11 sets the RD bit
    have hrd : ¬ s_rd_addr = 0#32 := not_dec_true hc
    refine goWj 11 rfl rfl rfl ?_; vrunVWSP FatWj_subst
    refine Brownfield.SJ.letIteT_rule rfl ?_ ?_
    · simp [S₂, Const.toBool, Const.ofL1, Brownfield.WJ.byte8_le, Brownfield.WJ.byte8_le8, WPair.lo, WPair.hi, Width.n]
      done
    · vrunVWSP FatWj_subst
      trace_state
      sorry
  · sorry

end

end Brownfield.WJ
