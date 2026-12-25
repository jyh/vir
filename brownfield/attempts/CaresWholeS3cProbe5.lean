/-
  STATUS-vir row 792 S3c-2 PROBE 5 (a design probe, never a proof: every goal ends in `sorry`): block 10 from a LITERAL
  12-zero header, folding the stepper's updates back into `put` by `simp only [put_set_q, put_get_q, …]` at each stop, then
  resuming `vrunVW`. Where does it stop next, and in what form?
-/
import Brownfield.GreenCaresWholeJS3c1

namespace Brownfield.WJP5
open VIRC VIRL1 VIRL2
open Brownfield.WJ (TWV goWj jWj FatWj_subst)
open Brownfield.SU (put)

theorem put_set_q (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (n : Nat) (h0 : 0 ≤ j)
    (hl : j < P.length) :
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

theorem put_get_q (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (h0 : 0 ≤ j) (hl : j < P.length) :
    put ua P g (ua + j) = ((P.getD j.toNat 0 : Nat) : Int) := by
  simp only [put]
  rw [if_pos (by omega)]
  have hk : (ua + j - ua).toNat = j.toNat := by omega
  rw [hk]

set_option linter.unusedVariables false in
example (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
    (s_dnsclass : BitVec 32) (s_type : BitVec 32) (s_id : BitVec 16) (s_rd : BitVec 32) (s_max_udp_size : BitVec 32) (s_retval : BitVec 32) (s_dnsclass_addr : BitVec 32) (s_type_addr : BitVec 32) (s_id_addr : BitVec 16) (s_rd_addr : BitVec 32) (s_max_udp_size_addr : BitVec 32) (s_len : BitVec 64) (s_buflen : BitVec 64) (s_w6 : BitVec 64) (s_w6137 : BitVec 64) (s_name_addr : Int) (s_p : Int) (s_48 : Bool) (s_65 : Bool) (g gB gL : Int → Int)
    (hroom : 12 ≤ (Lc : Int)) :
    TWV name call bufp buflenp Ln Lc fn v0 hC hB hL 10 s_dnsclass s_type s_id s_rd s_max_udp_size s_retval s_dnsclass_addr s_type_addr s_id_addr s_rd_addr s_max_udp_size_addr s_len s_buflen s_w6 s_w6137 0 s_name_addr s_p s_48 s_65 (put call [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] g) gB gL := by
  unfold TWV; refine goWj 10 rfl rfl rfl ?_; vrunVW FatWj_subst
  simp (disch := first | omega | simp) only [put_set_q, put_get_q, List.set_cons_zero,
    List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ, Int.reduceAdd, Int.reduceToNat]
  trace_state
  vrunVW FatWj_subst
  trace_state
  sorry

end Brownfield.WJP5
