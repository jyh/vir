/- STATUS-vir row 792 S3c-2d PROBE 11 (never a proof): block 51 (the OPT record) stepped from
  `put call (P ++ List.replicate 11 0) g` with |P| = q. Its four stores land INSIDE the suffix at q+1..q+4, so the fold
  `put_set_k` matches the address `ua + (t + k)` with t = |P| (after Int.add_assoc folds T's `q + 1 + 0` to `q + 1`) and
  sets the suffix's k-th cell. trace_state at the stop, then sorry. -/
import Brownfield.GreenCaresWholeJS3c2a

namespace Brownfield.WJP11
open VIRC VIRL1 VIRL2
open Brownfield.WJ (TWV goWj jWj FatWj_subst put_set_j put_set_jI put_get_j byte8_le byte8_le8)
open Brownfield.SL (not_dec_true)
open Brownfield.SU (put dec_false)

/-- A store into the suffix L of `P ++ L`, at |P| + k. -/
theorem put_set_k (ua : Int) (P L : List Nat) (g : Int → Int) (t k : Int) (n : Nat) (ht : t = P.length) (hk0 : 0 ≤ k)
    (hkl : k < L.length) :
    Function.update (put ua (P ++ L) g) (ua + (t + k)) (n : Int) = put ua (P ++ L.set k.toNat n) g := by
  have h := put_set_j ua (P ++ L) g (t + k) n (by omega) (by simp only [List.length_append]; omega)
  rw [h]
  congr 1
  have hk : (t + k).toNat = P.length + k.toNat := by omega
  rw [hk, List.set_append_right _ _ (by omega)]
  congr 2
  omega

/-- The same for an Int value not written as a cast (T's literal stores `0`, `41`). -/
theorem put_set_kI (ua : Int) (P L : List Nat) (g : Int → Int) (t k v : Int) (hv : 0 ≤ v) (ht : t = P.length)
    (hk0 : 0 ≤ k) (hkl : k < L.length) :
    Function.update (put ua (P ++ L) g) (ua + (t + k)) v = put ua (P ++ L.set k.toNat v.toNat) g := by
  have h := put_set_k ua P L g t k v.toNat ht hk0 hkl
  rw [Int.toNat_of_nonneg hv] at h
  exact h

macro "vfoldK" : tactic => `(tactic| simp (disch := first | omega | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_set]; omega) | simp) only [Brownfield.WJP11.put_set_k, Brownfield.WJP11.put_set_kI, Int.add_assoc, Int.reduceAdd, Int.reduceToNat, Int.toNat_natCast, List.replicate_succ, List.replicate_zero, List.set_cons_zero, List.set_cons_succ])

syntax "vstepVWSPK " ident : tactic
macro_rules
  | `(tactic| vstepVWSPK $h) => `(tactic| first
      | vstepVWS $h
      | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, WPair.lo, WPair.hi, Width.n] <;> first | vomega | exact Brownfield.WJ.byte8_le8 _)))

syntax "vrunVWSPK " ident : tactic
macro_rules
  | `(tactic| vrunVWSPK $h) => `(tactic| ((try vnorm $h); repeat (any_goals (first | (vstepVWSPK $h; try vnorm $h) | vfoldK))))

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)

theorem optW_probe11 (P : List Nat) (g : Int → Int) (q : Int) (hP : (P.length : Int) = q) (hq0 : 0 ≤ q)
    (hroom : q + 11 ≤ (Lc : Int)) (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (gB gL : Int → Int) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 51 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 (BitVec.ofNat 64 11) q s_name_addr s_p s_48 s_65 (put call (P ++ List.replicate 11 0) g) gB gL := by
  unfold TWV; refine goWj 51 rfl rfl rfl ?_; vrunVWSPK FatWj_subst
  trace_state
  sorry

end

end Brownfield.WJP11
