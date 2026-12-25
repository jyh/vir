/- STATUS-vir row 792 S3c-2d PROBE 10 (never a proof): block 46 (the question's tail) stepped from `put call P g` with
  |P| = q; the fold now appends (put_app_j / put_app_jI) and re-associates the list, so each of the five stores past P
  should fold into `put call (P ++ [0, b0, b1, b2, b3]) g`. trace_state at the stop, then sorry. -/
import Brownfield.GreenCaresWholeJS3c2a

namespace Brownfield.WJP10
open VIRC VIRL1 VIRL2
open Brownfield.WJ (TWV goWj jWj FatWj_subst put_set_j put_set_jI put_get_j byte8_le byte8_le8)
open Brownfield.SL (not_dec_true)
open Brownfield.SU (put put_snoc dec_false)

theorem tc_lo (x : BitVec 32) :
    (BitVec.setWidth WPair.p8_32.lo.n (Bin.and.ap x 255#Width.w32.n)).toNat = x.toNat % 256 := by
  show (BitVec.setWidth 8 (x &&& 255#32)).toNat = x.toNat % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h255]
  omega

theorem tc_hi (x : BitVec 32) :
    (BitVec.setWidth WPair.p8_32.lo.n
      (Bin.and.ap (x.sshiftRight (8#Width.w32.n).toNat) 255#Width.w32.n)).toNat = x.toNat / 256 % 256 := by
  show (BitVec.setWidth 8 ((x.sshiftRight 8) &&& 255#32)).toNat = x.toNat / 256 % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  have hx := x.isLt
  cases hm : x.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false hm]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.sshiftRight_eq_of_msb_true hm]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
    omega

theorem put_app_j (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (n : Nat) (hj : j = P.length) :
    Function.update (put ua P g) (ua + j) (n : Int) = put ua (P ++ [n]) g := by
  rw [put_snoc ua P g n (t := j) hj.symm]

theorem put_app_jI (ua : Int) (P : List Nat) (g : Int → Int) (j v : Int) (hv : 0 ≤ v) (hj : j = P.length) :
    Function.update (put ua P g) (ua + j) v = put ua (P ++ [v.toNat]) g := by
  have h := put_app_j ua P g j v.toNat hj
  rw [Int.toNat_of_nonneg hv] at h
  exact h

/-- The fold with appends: a store at |P| appends; the list is kept right-associated so the next length is read by simp. -/
macro "vfoldA" : tactic => `(tactic| simp (disch := first | omega | (simp only [List.length_append, List.length_cons, List.length_nil]; omega) | simp) only [Brownfield.WJ.put_set_j, Brownfield.WJ.put_set_jI, Brownfield.WJ.put_get_j,
  Brownfield.WJP10.put_app_j, Brownfield.WJP10.put_app_jI, Int.toNat_natCast, List.set_cons_zero, List.set_cons_succ,
  List.getD_cons_zero, List.getD_cons_succ, List.append_assoc, List.cons_append, List.nil_append, Int.reduceAdd,
  Int.reduceToNat])

syntax "vstepVWSPA " ident : tactic
macro_rules
  | `(tactic| vstepVWSPA $h) => `(tactic| first
      | vstepVWS $h
      | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, WPair.lo, WPair.hi, Width.n] <;> first | vomega | exact Brownfield.WJ.byte8_le8 _)))

syntax "vrunVWSPA " ident : tactic
macro_rules
  | `(tactic| vrunVWSPA $h) => `(tactic| ((try vnorm $h); repeat (any_goals (first | (vstepVWSPA $h; try vnorm $h) | vfoldA))))

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)

theorem endW_probe10 (P : List Nat) (g : Int → Int) (q : Int) (hP : (P.length : Int) = q) (hq0 : 0 ≤ q)
    (hroom : q + 5 ≤ (Lc : Int)) (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gB gL : Int → Int) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 46 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 q s_name_addr s_p s_48 s_65 (put call P g) gB gL := by
  unfold TWV; refine goWj 46 rfl rfl rfl ?_; vrunVWSPA FatWj_subst
  trace_state
  sorry

end

end Brownfield.WJP10
